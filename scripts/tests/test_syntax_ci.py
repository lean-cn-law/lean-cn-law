"""Required execution, bounded selection, raw-only caching and review handoff."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification import syntax_ci as ci
from verification.syntax_analysis import CachedSyntaxBackend, component_accounting, digest, model_lock
from scripts.tests.test_syntax_analysis import analysis


class RawCacheTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.models = self.root / 'models'
        self.models.mkdir()
        (self.models / 'resources.json').write_text('{}')
        (self.models / 'model.pt').write_bytes(b'fixture weights')
        versions = patch('verification.syntax_analysis.importlib.metadata.version', return_value='fixture')
        versions.start()
        self.addCleanup(versions.stop)
        self.lock = model_lock(self.models, 'fixture', 'fixture', 'tokenize')
        self.cache = self.root / 'cache'

    def backend(self):
        lock_digest = digest(json.dumps(self.lock, sort_keys=True, separators=(',', ':')))
        parser = Mock()
        parser.analyze.side_effect = lambda text: dict(analysis(text, list(text)), parserLockSha256=lock_digest)
        return CachedSyntaxBackend(self.models, self.lock, self.cache, lambda: parser), parser

    def test_hit_never_runs_parser_but_changed_source_does(self):
        first, parser = self.backend()
        row = first.analyze('甲乙。')
        self.assertEqual(first.misses, 1)
        second, unused = self.backend()
        self.assertEqual(second.analyze('甲乙。'), row)
        unused.analyze.assert_not_called()
        self.assertEqual(second.hits, 1)
        second.analyze('甲丙。')
        unused.analyze.assert_called_once_with('甲丙。')
        parser.analyze.assert_called_once()

    def test_raw_hit_does_not_accept_old_mapping_or_relations(self):
        backend, _ = self.backend()
        text = '甲乙。'
        raw = backend.analyze(text)
        broad = dict(start=0, end=2, quote='甲乙', model='Fixture.rule', mapping='Fixture.map')
        old = component_accounting(raw, text, [broad])
        new_backend, unused = self.backend()
        raw = new_backend.analyze(text)
        precise = [dict(broad, start=i, end=i+1, quote=text[i]) for i in (0, 1)]
        new = component_accounting(raw, text, precise)
        unused.analyze.assert_not_called()
        self.assertTrue(old['broadMappings'])
        self.assertFalse(new['broadMappings'])
        self.assertIsNone(new['confirmedRelationCoverage'])

    def test_corrupt_cache_is_reparsed_and_cannot_hide_wrong_offsets(self):
        backend, _ = self.backend()
        backend.analyze('甲乙。')
        cache = next(self.cache.glob('*.json'))
        for bad in ([], {'schema': 1}, dict(analysis('别的原文', list('别的原文')), parserLockSha256='wrong')):
            cache.write_text(json.dumps(bad))
            restored, parser = self.backend()
            restored.analyze('甲乙。')
            self.assertEqual(restored.invalid, 1)
            parser.analyze.assert_called_once()

    def test_asset_tampering_fails_even_with_a_populated_raw_cache(self):
        backend, _ = self.backend()
        backend.analyze('甲乙。')
        (self.models / 'model.pt').write_bytes(b'changed weights')
        with self.assertRaisesRegex(ValueError, 'hashes differ'):
            self.backend()

    def test_lock_and_adapter_implementation_changes_invalidate_raw_output(self):
        backend, _ = self.backend()
        backend.analyze('甲乙。')
        self.lock['configuration']['package'] = 'different-package'
        new, parser = self.backend()
        new.analyze('甲乙。')
        parser.analyze.assert_called_once()
        another, parser = self.backend()
        another.implementation = 'new adapter'
        another.analyze('甲乙。')
        parser.analyze.assert_called_once()


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.modules = {
            'CnLaw/Kernel/Core.lean': '',
            'CnLaw/Semantics/Shared/Tools.lean': 'import CnLaw.Kernel.Core\n',
            'CnLaw/Semantics/Fixture/A.lean': 'import CnLaw.Semantics.Shared.Tools\n',
            'CnLaw/Semantics/Fixture/B.lean': 'public import CnLaw.Semantics.Fixture.A\n',
            'CnLaw/Semantics/Other/Rule.lean': '/- import CnLaw.Semantics.Fixture.A -/\n'}
        for name, body in self.modules.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
        self.reg = {'groups': [{'imports': ['CnLaw.Semantics.Fixture.A']}]}

    def select(self, *paths):
        return ci.select_modules(list(paths), self.reg, self.root)

    def test_changed_module_and_transitive_consumers_are_selected(self):
        self.assertEqual(self.select('CnLaw/Semantics/Fixture/A.lean')['modules'],
                         ['CnLaw.Semantics.Fixture.A', 'CnLaw.Semantics.Fixture.B'])
        self.assertEqual(len(self.select('CnLaw/Kernel/Core.lean')['modules']), 3)
        self.assertEqual(self.select('docs/example.md')['modules'], [])

    def test_removed_module_keeps_its_current_consumers_visible(self):
        (self.root / 'CnLaw/Semantics/Fixture/A.lean').unlink()
        plan = self.select('CnLaw/Semantics/Fixture/A.lean')
        self.assertEqual(plan['modules'], ['CnLaw.Semantics.Fixture.B'])
        self.assertIn('CnLaw.Semantics.Fixture.A', plan['removedModules'])

    def test_parser_policy_change_selects_registered_subset_not_whole_repository(self):
        for path in ('scripts/verification/syntax_ci.py', 'scripts/verification/syntax-parser.lock.json',
                     'scripts/parsers.py', 'scripts/sync_registry.py', 'lean-toolchain',
                     'scripts/verification/check_semantics_conformance.py', 'scripts/semantic_mutation_check.py'):
            self.assertEqual(self.select(path)['modules'], ['CnLaw.Semantics.Fixture.A'])
        fallback = ci.select_modules([], self.reg, self.root, force_all=True)
        self.assertIn('CnLaw.Semantics.Other.Rule', fallback['modules'])
        self.assertEqual(fallback['changedPaths'], [])
        self.assertTrue(fallback['fullScopeFallback'])

    def test_source_change_keys_come_from_versioned_metadata(self):
        folder = self.root / 'corpus/fixture'
        folder.mkdir(parents=True)
        (folder / 'sources.json').write_text(json.dumps([
            dict(law_id='fixture', edition='v1', file='one.txt'),
            dict(law_id='fixture', edition='v2', file='two.txt')]))
        self.assertEqual(ci.corpus_change_keys(['corpus/fixture/one.txt'], self.root), {('fixture', 'v1')})
        self.assertEqual(ci.corpus_change_keys(['corpus/fixture/sources.json'], self.root),
                         {('fixture', 'v1'), ('fixture', 'v2')})
        per_path = ci.corpus_change_selection(['corpus/fixture/one.txt', 'corpus/unregistered.txt'], self.root)
        self.assertEqual(per_path['corpus/fixture/one.txt'], {('fixture', 'v1')})
        self.assertEqual(per_path['corpus/unregistered.txt'], set())

    def test_compiled_source_selection_accepts_explicit_empty_scope(self):
        binding = dict(module='Fixture.A', directModel=True, registration='registered', law='fixture',
                       edition='v1', article=1, suffix=0, paragraph='1', quotation='甲。',
                       declaration='Fixture.A.rule', mappedText=[])
        backend = Mock()
        for options in (dict(selected_modules=[]),
                        dict(selected_modules=['Fixture.A'], selected_source_keys={('fixture', 'v2')})):
            result = ci.gen.syntax_source_report([binding], {}, backend, **options)
            self.assertEqual(result['articles'], [])
        backend.analyze.assert_not_called()

    def test_bounded_discovery_does_not_compile_the_full_registration_inventory(self):
        with patch.object(ci.gen, 'ROOT', self.root), \
             patch('verification.check_semantics_conformance.edition_owner_candidates', return_value=set()), \
             patch('verification.check_semantics_conformance.organization_owner_candidates', return_value=set()), \
             patch.object(ci.gen.subprocess, 'run', return_value=Mock(stdout='')) as run:
            ci.gen.discover_bindings(self.reg, only_modules=['CnLaw.Semantics.Fixture.B'])
        self.assertEqual(run.call_args_list[0].args[0],
                         ['lake', 'build', 'CnLawNormVerify.Discovery', 'CnLaw.Semantics.Fixture.B'])


class EventScopeTests(unittest.TestCase):
    def test_multi_commit_push_uses_before_and_removed_metadata_is_not_lost(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            def git(*args):
                return subprocess.check_output(['git', '-c', 'user.name=Fixture',
                    '-c', 'user.email=fixture@example.invalid', *args], cwd=root, stderr=subprocess.DEVNULL).decode().strip()
            git('init', '-b', 'main')
            folder = root / 'corpus/fixture'
            folder.mkdir(parents=True)
            manifest = folder / 'sources.json'
            manifest.write_text(json.dumps([dict(law_id='fixture', edition='v0', file='old.txt')]))
            git('add', '--', 'corpus/fixture/sources.json')
            git('commit', '-m', 'base')
            before = git('rev-parse', 'HEAD')
            rule = root / 'CnLaw/Semantics/Fixture/A.lean'
            rule.parent.mkdir(parents=True)
            rule.write_text('def fixture := true\n')
            manifest.write_text(json.dumps([dict(law_id='fixture', edition='v1', file='new.txt')]))
            git('add', '--', 'CnLaw/Semantics/Fixture/A.lean', 'corpus/fixture/sources.json')
            git('commit', '-m', 'model and source')
            (root / 'README.md').write_text('docs\n')
            git('add', '--', 'README.md')
            git('commit', '-m', 'docs')
            base, fallback = ci.ci_base('push', before, root)
            self.assertEqual(base, before)
            self.assertFalse(fallback)
            self.assertIn('CnLaw/Semantics/Fixture/A.lean', ci.changed_paths(base, root))
            keys = ci.corpus_change_selection(['corpus/fixture/sources.json'], root, base)
            self.assertEqual(keys['corpus/fixture/sources.json'], {('fixture', 'v0'), ('fixture', 'v1')})
            _, fallback = ci.ci_base('push', '0' * 40, root)
            self.assertTrue(fallback)


class ReviewAndWorkflowTests(unittest.TestCase):
    def test_mixed_source_changes_cannot_narrow_away_an_unresolved_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            registrations = Path(tmp) / 'registrations.json'
            registrations.write_text('{}')
            plan = dict(modules=['Fixture.Model'], corpusChanges=['corpus/known.txt', 'corpus/unknown.txt'],
                        policyChanged=False, changedPaths=['corpus/known.txt', 'corpus/unknown.txt'])
            backend = Mock(lock_digest='lock', hits=0, misses=0, invalid=0)
            empty = dict(articles=[], pendingSources=[], scope={})
            with patch.object(ci.gen, 'REGISTRATIONS', registrations), \
                 patch.object(ci.gen, 'with_validity_snapshots', side_effect=lambda r:r), \
                 patch.object(ci.gen, 'discover_bindings', return_value=[]), \
                 patch.object(ci.gen, 'registered_sources', return_value={}), \
                 patch.object(ci.gen, 'syntax_source_report', return_value=empty) as report, \
                 patch.object(ci, 'CachedSyntaxBackend', return_value=backend), \
                 patch.object(ci, 'corpus_change_selection', return_value={
                     'corpus/known.txt': {('fixture', 'v1')}, 'corpus/unknown.txt': set()}), \
                 patch.object(ci.subprocess, 'check_output', return_value=b'a' * 40):
                result = ci.run(plan, 'base', Path(tmp), {}, Path(tmp))
            self.assertIsNone(report.call_args.kwargs['selected_source_keys'])
            self.assertEqual(report.call_args.kwargs['selected_modules'], ['Fixture.Model'])
            self.assertEqual(result['sourceSelectionStatus'], 'requiresReview')
            self.assertEqual(result['findings'][0]['evidence']['paths'], ['corpus/unknown.txt'])

    def test_one_modeled_source_does_not_hide_another_unmodeled_edition(self):
        with tempfile.TemporaryDirectory() as tmp:
            registrations = Path(tmp) / 'registrations.json'
            registrations.write_text('{}')
            plan = dict(modules=['Fixture.Model'], corpusChanges=['corpus/one.txt', 'corpus/two.txt'],
                        policyChanged=False, changedPaths=['corpus/one.txt', 'corpus/two.txt'])
            binding = dict(directModel=True, registration='registered', module='Fixture.Model', law='fixture', edition='v1')
            backend = Mock(lock_digest='lock', hits=0, misses=0, invalid=0)
            empty = dict(articles=[], pendingSources=[], scope={})
            with patch.object(ci.gen, 'REGISTRATIONS', registrations), \
                 patch.object(ci.gen, 'with_validity_snapshots', side_effect=lambda r:r), \
                 patch.object(ci.gen, 'discover_bindings', return_value=[binding]), \
                 patch.object(ci.gen, 'registered_sources', return_value={}), \
                 patch.object(ci.gen, 'syntax_source_report', return_value=empty) as report, \
                 patch.object(ci, 'CachedSyntaxBackend', return_value=backend), \
                 patch.object(ci, 'corpus_change_selection', return_value={
                     'corpus/one.txt': {('fixture', 'v1')}, 'corpus/two.txt': {('fixture', 'v2')}}), \
                 patch.object(ci.subprocess, 'check_output', return_value=b'a' * 40):
                result = ci.run(plan, 'base', Path(tmp), {}, Path(tmp))
                registered_keys = report.call_args.kwargs['selected_source_keys']
                binding['registration'] = 'pending'
                pending = ci.run(plan, 'base', Path(tmp), {}, Path(tmp))
                self.assertEqual(report.call_args.kwargs['selected_source_keys'], set())
                self.assertEqual(report.call_args.kwargs['selected_modules'], ['Fixture.Model'])
            self.assertEqual(registered_keys, {('fixture', 'v1')})
            self.assertEqual(result['findings'][0]['evidence']['sourceKeys'], [('fixture', 'v2')])
            self.assertEqual(result['sourceSelectionStatus'], 'some-sources-without-models')
            self.assertEqual(pending['findings'][0]['evidence']['sourceKeys'], [('fixture', 'v1'), ('fixture', 'v2')])
            self.assertEqual(pending['sourceSelectionStatus'], 'no-bound-models-for-changed-source')

    def test_findings_keep_full_indexed_components_and_name_ambiguity(self):
        raw = analysis('甲乙。', list('甲乙。'))
        raw['parts'][-1]['words'][0]['pos'] = 'PUNCT'
        links = [dict(start=0, end=2, quote='甲乙', model='Fixture.rule', mapping='Fixture.map'),
                 dict(start=0, end=1, quote='甲', model='Fixture.rule', mapping='Fixture.part')]
        accounting = component_accounting(raw, '甲乙。', links)
        article = dict(key=['fixture', 'v1', 1, 0], status='analyzed', sourceFile='corpus/fixture.txt',
            sourceFileSha256='digest', sourceStart=0, sourceEnd=3, componentAccounting=accounting,
            unresolvedMappingLocations=[], nameEvidence={'uses': [{'status': 'ambiguous'}]}, semanticFacetLinks=[])
        row = ci.review_findings({'articles': [article], 'pendingSources': []}, 'a' * 40)[0]
        evidence = row['evidence']
        self.assertEqual(evidence['candidateComponentIndices'], [1])
        self.assertEqual(evidence['components'], accounting['components'])
        for relation in evidence['relations']:
            self.assertLess(max(relation['head'], relation['dependent']), len(evidence['components']))
        self.assertEqual(evidence['nameEvidence'], article['nameEvidence'])
        article['componentAccounting'] = dict(components=[], relations=[], links=[], broadMappings=[])
        self.assertEqual(len(ci.review_findings({'articles': [article], 'pendingSources': []}, 'a' * 40)), 1)

    def test_dotted_positions_preserve_digits_and_unknown_address_has_no_fake_target(self):
        row = ci.finding('syntax.pending', ['fixture', 'v1', '21.03', 0], {}, 'a' * 40)
        self.assertEqual(row['reviewTarget']['provision']['article'], {'base': 21, 'extension': {'dotted': '03'}})
        row = ci.finding('syntax.pending', ['fixture', 'v1', 'unknown', 0], {}, 'a' * 40)
        self.assertIsNone(row['reviewTarget'])

    def test_missing_source_is_a_review_target_not_an_approved_or_failed_model(self):
        report = {'articles': [dict(key=['fixture', 'v1', 12, 2], status='independentSourceUnavailable')],
                  'pendingSources': [dict(declaration='Fixture.pending', status='registrationPending')]}
        rows = ci.review_findings(report, 'a' * 40)
        row = rows[0]
        self.assertEqual(row['status'], 'pending')
        self.assertEqual(row['severity'], 'review')
        target = row['reviewTarget']
        self.assertEqual(target['revision'], 'a' * 40)
        self.assertEqual(target['provision']['edition'], 'v1')
        self.assertEqual(target['provision']['article'], {'base': 12, 'extension': 2})
        self.assertIsNone(rows[1]['reviewTarget'])
        changed = copy.deepcopy(report)
        changed['articles'][0]['key'][1] = 'v2'
        self.assertNotEqual(ci.review_findings(changed, 'a' * 40)[0]['reviewTarget'], target)

    def test_zero_eligible_run_needs_no_parser_and_does_not_claim_coverage(self):
        plan = dict(modules=[], changedPaths=[], removedModules=[])
        with patch.object(ci.subprocess, 'check_output', return_value=b'a' * 40):
            result = ci.run(plan, 'base', Path('missing-models'), {}, Path('missing-cache'))
        self.assertEqual(result['accounting']['eligibleModules'], 0)
        self.assertIsNone(result['confirmedComponentCoverage'])
        self.assertEqual(result['legalVerdict'], 'notEvaluated')
        plan['removedModules'] = ['CnLaw.Semantics.Fixture.Removed']
        with patch.object(ci.subprocess, 'check_output', return_value=b'a' * 40):
            removed = ci.run(plan, 'base', Path('missing-models'), {}, Path('missing-cache'))
        self.assertEqual(removed['findings'][0]['kind'], 'syntax.removed-model-module')
        self.assertEqual(removed['findings'][0]['evidence']['baseRevision'], 'base')

    def test_required_aggregate_rejects_failure_cancel_and_unexpected_skip(self):
        root = Path(__file__).resolve().parents[2]
        workflow = (root / '.github/workflows/ci.yml').read_text()
        block = workflow.split('\n  verify:\n')[1].split('\n  verify-national:')[0]
        self.assertIn('verify-syntax]', block)
        script = block.split('        run: |\n', 1)[1]
        script = '\n'.join(line[10:] for line in script.splitlines())
        env = dict(os.environ, SCOPE='success', DOCS_ONLY='false', CORE='success',
                   REGRESSIONS='success', ADVISORY='success', EVENT='pull_request')
        for status in ('success', 'failure', 'cancelled', 'skipped'):
            result = subprocess.run(['bash', '-c', script], env=dict(env, SYNTAX=status), capture_output=True)
            self.assertEqual(result.returncode == 0, status == 'success', result.stderr)
        result = subprocess.run(['bash', '-c', script], env=dict(env, DOCS_ONLY='true',
            REGRESSIONS='skipped', ADVISORY='skipped', SYNTAX='skipped'), capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_download_is_separate_and_cached_asset_mismatch_never_loads_parser(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'resources.json').write_text('{}')
            with patch.object(ci, 'model_lock', return_value={'wrong': True}):
                with self.assertRaisesRegex(ValueError, 'reviewed parser lock'):
                    ci.prepare_models(directory, {'files': {'resources.json': 'digest'}, 'configuration': {}})

    def test_tool_failure_produces_failed_evidence_and_propagates(self):
        with tempfile.TemporaryDirectory() as tmp:
            lock = Path(tmp) / 'lock.json'
            lock.write_text('{}')
            output = Path(tmp) / 'review.json'
            with patch.object(ci, 'changed_paths', return_value=[]), \
                 patch.object(ci, 'select_modules', return_value={'modules': ['Fixture']}), \
                 patch.object(ci, 'run', side_effect=RuntimeError('parser unavailable')):
                with self.assertRaisesRegex(RuntimeError, 'parser unavailable'):
                    ci.main(['--base', 'base', '--models', tmp, '--lock', str(lock), '--output', str(output)])
            evidence = json.loads(output.read_text())
            self.assertEqual(evidence['runStatus'], 'failed')
            self.assertEqual(evidence['legalVerdict'], 'notEvaluated')

    def test_missing_or_previous_commit_evidence_cannot_make_the_job_successful(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / 'evidence.json'
            with self.assertRaisesRegex(SystemExit, 'Missing required'):
                ci.main(['--check-evidence', '--output', str(output)])
            self.assertEqual(json.loads(output.read_text())['runStatus'], 'failed')
            evidence = dict(schema=ci.SCHEMA, runStatus='complete', revision='previous', accounting={}, findings=[])
            output.write_text(json.dumps(evidence))
            with patch.object(ci.subprocess, 'check_output', return_value=b'a' * 40):
                with self.assertRaisesRegex(SystemExit, 'this commit'):
                    ci.main(['--check-evidence', '--output', str(output)])
                evidence['revision'] = 'a' * 40
                output.write_text(json.dumps(evidence))
                ci.main(['--check-evidence', '--output', str(output)])


if __name__ == '__main__':
    unittest.main()
