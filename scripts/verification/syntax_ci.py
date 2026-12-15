"""Required incremental syntax accounting; legal review stays downstream.

Only raw parser output is cached. Current compiled source/model joins are
rebuilt each run. Findings use the existing review-target shape and a generic
kind/layer/location/status/evidence envelope, consumable by review exporters.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from generation import build_norm_verify as gen
from verification.syntax_analysis import CachedSyntaxBackend, model_lock

SCHEMA = 'norm-semantics-syntax-review/1'
POLICY = ('scripts/verification/syntax', 'scripts/generation/build_norm_verify.py',
          'CnLawNormVerify/', 'scripts/norm_verify_registrations.json',
          '.github/workflows/ci.yml', 'scripts/parsers.py', 'scripts/sync_registry.py',
          'scripts/semantic_mutation_check.py', 'scripts/verification/check_semantics_conformance.py',
          'lean-toolchain', 'lakefile.', 'lake-manifest.json')


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + '\n'


def changed_paths(base, root=ROOT):
    return sorted(filter(None, subprocess.check_output(
        ['git', 'diff', '--name-only', '--no-renames', '-z', base, 'HEAD'],
        cwd=root).decode('utf-8').split('\0')))


def ci_base(event, before, root=ROOT):
    """A push may contain several commits; HEAD^1 is only the PR merge base."""
    if event == 'pull_request':
        return subprocess.check_output(['git', 'rev-parse', 'HEAD^1'], cwd=root).decode().strip(), False
    if event == 'push' and re.fullmatch(r'[0-9a-f]{40}', before or '') and before != '0' * 40:
        available = subprocess.run(['git', 'cat-file', '-e', before + '^{commit}'], cwd=root,
                                   capture_output=True).returncode == 0
        if not available:
            available = subprocess.run(['git', 'fetch', '--no-tags', '--depth=1', 'origin', before],
                                       cwd=root, capture_output=True).returncode == 0
        if available:
            return before, False
    parent = subprocess.run(['git', 'rev-parse', '--verify', 'HEAD^1'], cwd=root, capture_output=True)
    if parent.returncode == 0:
        return parent.stdout.decode().strip(), True
    empty = subprocess.check_output(['git', 'hash-object', '-w', '-t', 'tree', '--stdin'],
                                    input=b'', cwd=root).decode().strip()
    return empty, True


def select_modules(paths, registrations, root=ROOT, *, force_all=False):
    """Import syntax is a conservative scope hint, never a legal judgment."""
    from sync_registry import discover_cnlaw_modules
    from semantic_mutation_check import mask_lean_source
    inventory = discover_cnlaw_modules(root)
    semantics = {m for m in inventory if m.startswith('CnLaw.Semantics.')}
    reverse = defaultdict(set)
    for module in inventory:
        text = root.joinpath(*module.split('.')).with_suffix('.lean').read_text(encoding='utf-8')
        for match in re.finditer(r'^\s*(?:(?:public|meta)\s+)?import\s+([^\n]+)',
                                 mask_lean_source(text), re.MULTILINE):
            for imported in match[1].split():
                reverse[imported].add(module)
    seeds = {p[:-5].replace('/', '.') for p in paths
             if p.startswith('CnLaw/') and p.endswith('.lean')}
    reached, queue = set(), list(seeds)
    while queue:
        module = queue.pop()
        if module in reached:
            continue
        reached.add(module)
        queue.extend(reverse[module] - reached)
    policy = any(p.startswith(POLICY) for p in paths)
    corpus = [p for p in paths if p.startswith('corpus/')]
    selected = semantics & reached
    if policy or corpus:
        selected |= {m for g in registrations['groups'] for m in g['imports'] if m in semantics}
    if force_all:
        selected = semantics
    return {'modules': sorted(selected), 'changedPaths': paths,
            'selection': 'all-models-fallback' if force_all else
                         'registered-and-affected' if policy or corpus else 'affected-import-closure',
            'policyChanged': policy, 'corpusChanges': corpus,
            'removedModules': sorted(seeds - set(inventory)), 'fullScopeFallback': force_all}


def corpus_change_selection(paths, root=ROOT, base=None):
    """Resolve each path through both metadata trees; retain unknown paths."""
    root = root.resolve()
    resolved = {path: set() for path in paths}
    manifests = set((root / 'corpus').rglob('sources.json')) | {
        root / path for path in paths if path.endswith('/sources.json')}
    for manifest in sorted(manifests):
        relative = manifest.relative_to(root).as_posix()
        versions = [json.loads(manifest.read_text(encoding='utf-8'))] if manifest.is_file() else []
        if base and relative in resolved:
            previous = subprocess.run(['git', 'show', f'{base}:{relative}'], cwd=root, capture_output=True)
            if previous.returncode == 0:
                versions.append(json.loads(previous.stdout))
        for rows in versions:
            if not isinstance(rows, list):
                continue
            for row in rows:
                if not isinstance(row, dict) or not all(row.get(k) for k in ('law_id', 'edition', 'file')):
                    continue
                file = (manifest.parent / row['file']).resolve()
                if not file.is_relative_to((root / 'corpus').resolve()):
                    raise ValueError('Source metadata escapes corpus')
                for path in (relative, file.relative_to(root).as_posix()):
                    if path in resolved:
                        resolved[path].add((row['law_id'], row['edition']))
    return resolved


def corpus_change_keys(paths, root=ROOT):
    return set().union(*corpus_change_selection(paths, root).values())


def finding(kind, key, evidence, revision, *, models=(), paragraph='0', law_identity=None):
    location = dict(zip(('law', 'edition', 'article', 'suffix'), key))
    identity = canonical([kind, location, paragraph, evidence, sorted(models)])
    article = {'base': key[2], 'extension': key[3]} if type(key[2]) is int else None
    if isinstance(key[2], str) and re.fullmatch(r'[1-9][0-9]*\.[0-9]+', key[2]) and key[3] == 0:
        part, digits = key[2].split('.')
        article = {'base': int(part), 'extension': {'dotted': digits}}
    target = {'provision': {'law': law_identity or {'registered': key[0]}, 'edition': key[1],
                           'article': article, 'paragraph': paragraph},
              'revision': revision, 'subject': {'verificationFinding': {
                  'findingId': 'syntax:' + hashlib.sha256(identity.encode()).hexdigest(),
                  'relatedReadingId': None}}}
    return {'kind': kind, 'layer': 'syntax', 'location': location,
            'status': 'pending', 'severity': 'review', 'reviewTarget': target if article is not None else None,
            'models': sorted(models), 'evidence': evidence}


def review_findings(report, revision):
    """No POS, dependency label or unknown composite can certify a legal error."""
    result = []
    for article in report['articles']:
        key = article['key']
        if article['status'] != 'analyzed':
            result.append(finding('syntax.' + article['status'], key, article, revision))
            continue
        accounting = article['componentAccounting']
        links = accounting['links']
        models = {link['model'] for link in links}
        # Keep punctuation in the raw artifact, but don't create a separate
        # review question for each punctuation mark.
        components = accounting['components']
        candidates = [i for i, c in enumerate(components)
                      if c['status'] != 'separatelyLinked' and any(w['pos'] != 'PUNCT' for w in c['words'])]
        if any(not 0 <= i < len(components) for r in accounting['relations'] for i in (r['head'], r['dependent'])):
            raise ValueError('Review relationship has no component endpoint')
        evidence = {'sourceFile': article['sourceFile'], 'sourceFileSha256': article['sourceFileSha256'],
                    'sourceStart': article['sourceStart'], 'sourceEnd': article['sourceEnd'],
                    'sourceText': article.get('analysis', {}).get('text'),
                    'components': components, 'candidateComponentIndices': candidates,
                    'relations': accounting['relations'],
                    'broadMappings': accounting['broadMappings'], 'links': links,
                    'unresolvedMappingLocations': article['unresolvedMappingLocations'],
                    'nameEvidence': article.get('nameEvidence', {}),
                    'semanticFacetLinks': article.get('semanticFacetLinks', [])}
        names = evidence['nameEvidence']
        if (candidates or accounting['relations'] or accounting['broadMappings'] or article['unresolvedMappingLocations']
                or names.get('uses') or names.get('definitions') or evidence['semanticFacetLinks']):
            result.append(finding('syntax.component-relationship-review', key, evidence, revision, models=models))
    for source in report['pendingSources']:
        # Pending law IDs must not be forged into a registered ReviewTarget.
        result.append({'kind': 'syntax.registration-pending', 'layer': 'syntax',
                       'status': 'pending', 'severity': 'review', 'evidence': source,
                       'reviewTarget': None})
    return result


def prepare_models(directory, lock):
    """Explicit setup only. Verification itself never downloads models."""
    if not directory.exists() or not all((directory / name).is_file() for name in lock['files']):
        import stanza
        stanza.download(lock['configuration']['language'], model_dir=str(directory),
                        package=lock['configuration']['package'],
                        processors=lock['configuration']['processors'], verbose=False)
    if model_lock(directory, **lock['configuration']) != lock:
        raise ValueError('Downloaded/cached assets differ from the reviewed parser lock')


def run(plan, base, models, lock, cache, *, root=ROOT):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root).decode().strip()
    output = {'schema': SCHEMA, 'revision': revision, 'baseRevision': base, 'selection': plan,
              'runStatus': 'complete', 'findings': [], 'articles': [], 'pendingSources': [],
              'legalVerdict': 'notEvaluated', 'confirmedComponentCoverage': None,
              'completionMeaning': 'tool-execution-only'}
    for module in plan.get('removedModules', []):
        if module.startswith('CnLaw.Semantics.'):
            output['findings'].append({'kind': 'syntax.removed-model-module', 'layer': 'alignment',
                'status': 'pending', 'severity': 'review', 'reviewTarget': None,
                'evidence': {'module': module, 'baseRevision': base,
                             'previousPath': module.replace('.', '/') + '.lean'}})
    if not plan['modules']:
        output['accounting'] = {'eligibleModules': 0, 'analyzedArticles': 0, 'reason': 'no-affected-models'}
        return output
    start = time.monotonic()
    registrations = gen.with_validity_snapshots(json.loads(gen.REGISTRATIONS.read_text(encoding='utf-8')))
    bindings = gen.discover_bindings(registrations, only_modules=plan['modules'])
    discovery_seconds = time.monotonic() - start
    sources = gen.registered_sources(registrations)
    if plan['corpusChanges'] and not plan['policyChanged'] and not plan.get('fullScopeFallback') and not any(
            p.startswith('CnLaw/') for p in plan['changedPaths']):
        resolved = corpus_change_selection(plan['corpusChanges'], root, base)
        wanted = set().union(*resolved.values())
        unresolved = [path for path, keys in resolved.items() if not keys]
        if wanted and not unresolved:
            def matches(b, key):
                if b.get('registration') != 'registered':
                    return False
                if (b.get('law'), b.get('edition')) == key:
                    return True
                return any(gen.source_matches(s, b.get('law'), b.get('edition')) and
                           gen.source_matches(s, *key)
                           for s in sources.values())
            def relevant(b):
                return any(matches(b, key) for key in wanted)
            selected = {b['module'] for b in bindings if b.get('directModel') and relevant(b)}
            source_keys = {(b['law'], b['edition']) for b in bindings if b.get('directModel') and relevant(b)}
            # A pending key with the same spelling is review evidence only;
            # it cannot discharge the registered source's missing binding.
            selected |= {b['module'] for b in bindings if b.get('directModel')
                         and b.get('registration') == 'pending' and (b.get('law'), b.get('edition')) in wanted}
            missing = {key for key in wanted if not any(b.get('directModel') and matches(b, key) for b in bindings)}
            if missing:
                output['sourceSelectionStatus'] = ('some-sources-without-models' if source_keys else
                                                    'no-bound-models-for-changed-source')
                output['findings'].append({'kind': 'syntax.source-without-model', 'layer': 'alignment',
                    'status': 'pending', 'severity': 'review', 'reviewTarget': None,
                    'evidence': {'sourceKeys': sorted(missing), 'changedPaths': plan['corpusChanges']}})
        else:
            selected = set(plan['modules'])  # unresolved metadata cannot silently skip the check
            source_keys = None
            output['sourceSelectionStatus'] = 'requiresReview'
            output['findings'].append({'kind': 'syntax.source-selection-unresolved', 'layer': 'alignment',
                'status': 'pending', 'severity': 'review', 'reviewTarget': None,
                'evidence': {'paths': unresolved, 'fallback': 'registered-and-affected'}})
    else:
        selected = set(plan['modules'])
        source_keys = None
    start = time.monotonic()
    backend = CachedSyntaxBackend(models, lock, cache)
    report = gen.syntax_source_report(bindings, sources, backend, selected_modules=sorted(selected),
                                     selected_source_keys=source_keys)
    # One canonical copy of indexed component/relationship evidence lives in
    # findings. Articles retain source/status summaries instead of duplicating
    # the full analysis and joins in an upload twice.
    heavy = {'analysis', 'componentAccounting', 'nameEvidence', 'semanticFacetLinks', 'textAccounting'}
    output.update(articles=[{k: v for k, v in article.items() if k not in heavy}
                            for article in report['articles']],
                  pendingSources=report['pendingSources'], scope=report['scope'])
    output['findings'].extend(review_findings(report, revision))
    output['parserLockSha256'] = backend.lock_digest
    output['accounting'] = {'eligibleModules': len(selected),
        'articleStatuses': dict(Counter(a['status'] for a in report['articles'])),
        'analyzedArticles': sum(a['status'] == 'analyzed' for a in report['articles']),
        'discoverySeconds': round(discovery_seconds, 3),
        'analysisAndJoinsSeconds': round(time.monotonic() - start, 3),
        'rawCacheHits': backend.hits, 'rawCacheMisses': backend.misses, 'invalidCacheEntries': backend.invalid}
    return output


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base')
    parser.add_argument('--ci', action='store_true', help='use PR merge base or full multi-commit push range')
    parser.add_argument('--plan-only', action='store_true')
    parser.add_argument('--prepare-models', action='store_true')
    parser.add_argument('--check-evidence', action='store_true', help='fail if the required run did not produce current evidence')
    parser.add_argument('--models', type=Path)
    parser.add_argument('--lock', type=Path)
    parser.add_argument('--cache', type=Path, default=ROOT / 'build/syntax-cache')
    parser.add_argument('--output', type=Path, default=ROOT / 'build/syntax-review.json')
    args = parser.parse_args(argv)
    if args.check_evidence:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        if not args.output.is_file():
            args.output.write_text(canonical({'schema': SCHEMA, 'runStatus': 'failed',
                'legalVerdict': 'notEvaluated', 'findings': [{
                    'kind': 'syntax.analysis-unavailable', 'layer': 'tooling', 'status': 'pending',
                    'severity': 'review', 'reviewTarget': None,
                    'evidence': {'reason': 'Required analysis did not produce evidence; inspect setup/run logs.'}}]}),
                encoding='utf-8')
            raise SystemExit('Missing required syntax evidence')
        evidence = json.loads(args.output.read_text(encoding='utf-8'))
        revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT).decode().strip()
        if (evidence.get('schema') != SCHEMA or evidence.get('runStatus') != 'complete'
                or evidence.get('revision') != revision or not isinstance(evidence.get('accounting'), dict)
                or not isinstance(evidence.get('findings'), list)):
            raise SystemExit('Syntax evidence failed or does not describe this commit')
        return
    if args.prepare_models:
        if not args.models or not args.lock or args.base or args.ci:
            parser.error('setup requires models/lock and is separate from verification')
        prepare_models(args.models, json.loads(args.lock.read_text(encoding='utf-8')))
        return
    full_scope = False
    if args.ci:
        if args.base:
            parser.error('choose an explicit base or CI event scope')
        args.base, full_scope = ci_base(os.environ.get('GITHUB_EVENT_NAME'), os.environ.get('SYNTAX_EVENT_BEFORE'))
    if not args.base or (not args.plan_only and (not args.models or not args.lock)):
        parser.error('verification requires base, models and lock')
    registrations = json.loads(gen.REGISTRATIONS.read_text(encoding='utf-8'))
    paths = changed_paths(args.base)
    plan = select_modules(paths, registrations, force_all=full_scope)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.plan_only:
        args.output.write_text(canonical(plan), encoding='utf-8')
        if os.environ.get('GITHUB_OUTPUT'):
            with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as file:
                file.write('has_work=' + str(bool(plan['modules'])).lower() + '\n')
        print(f"Syntax scope: {len(plan['modules'])} affected modules ({plan['selection']})")
        return
    try:
        result = run(plan, args.base, args.models, json.loads(args.lock.read_text(encoding='utf-8')), args.cache)
    except Exception as error:
        problem = {'errorType': type(error).__name__, 'error': str(error)}
        args.output.write_text(canonical({'schema': SCHEMA, 'runStatus': 'failed', 'selection': plan,
            'baseRevision': args.base, 'legalVerdict': 'notEvaluated', **problem,
            'findings': [{'kind': 'syntax.analysis-unavailable', 'layer': 'tooling',
                'status': 'pending', 'severity': 'review', 'reviewTarget': None, 'evidence': problem}]}), encoding='utf-8')
        raise
    args.output.write_text(canonical(result), encoding='utf-8')
    counts = result['accounting']
    statuses = counts.get('articleStatuses', {})
    summary = ('### 原文成分与关系检查\n\n' +
        f"- 范围：{counts['eligibleModules']}个模型模块；{counts['analyzedArticles']}组条文／版别已分析。\n" +
        f"- 缺独立正文：{statuses.get('independentSourceUnavailable', 0)}组；布局待核：{statuses.get('sourceLayoutRequiresReview', 0)}组；待人工审阅：{len(result['findings'])}项。\n" +
        f"- 耗时：发现{counts.get('discoverySeconds', 0)}秒，解析及对应{counts.get('analysisAndJoinsSeconds', 0)}秒；原始缓存命中{counts.get('rawCacheHits', 0)}次、新解析{counts.get('rawCacheMisses', 0)}次。\n\n" +
        '查看 syntax-review 产物。任务成功只表示工具执行完成，待审不计确定覆盖；确定遗漏仍由必需文字／类型化门禁阻断。\n')
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as file:
            file.write(summary)
    print(summary)


if __name__ == '__main__':
    main()
