"""Lossless syntax evidence, independent of any law or legal interpretation.

The optional neural backend runs offline against a hashed model directory.
Token/POS/dependency labels are candidates, never a legal verdict. Ordinary
regressions import this module without importing torch or downloading models.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path

SCHEMA = 1


def digest(text: str) -> str:
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def _integer(value):
    return type(value) is int


def validate_analysis(analysis: dict, source: str, *, expected_mode: str | None = None) -> None:
    """Validate against independently supplied text, not the artifact's own quote.

    Spaces and punctuation remain source characters. Python character offsets
    and Lean-compatible UTF-8 byte offsets are checked separately. A successful
    check proves span integrity only, not the correctness of a dependency edge.
    """
    if analysis.get('schema') != SCHEMA or type(analysis.get('schema')) is not int:
        raise ValueError('Unsupported syntax schema')
    if analysis.get('sourceSha256') != digest(source) or analysis.get('text') != source:
        raise ValueError('Syntax evidence differs from independent source')
    mode = analysis.get('mode')
    if mode not in ('unconstrained', 'nameConstrained') or (expected_mode is not None and mode != expected_mode):
        raise ValueError('Syntax mode differs from caller expectation')
    constraint_fields = ('protectedNames', 'unconstrained', 'constraintSemanticStatus')
    if mode == 'unconstrained' and any(key in analysis for key in constraint_fields):
        raise ValueError('Constraint fields cannot masquerade as an unconstrained analysis')
    parts = analysis.get('parts')
    if not isinstance(parts, list):
        raise ValueError('Syntax parts must be a list')
    cursor = 0
    previous_sentence = -1
    sentences = {}
    for part in parts:
        if not isinstance(part, dict):
            raise ValueError('Invalid syntax interval')
        start, end = part.get('start'), part.get('end')
        if not (_integer(start) and _integer(end) and start == cursor < end <= len(source)):
            raise ValueError('Missing, overlapping or unordered source interval')
        if part.get('text') != source[start:end]:
            raise ValueError('Syntax interval does not quote source')
        if not all(_integer(part.get(k)) for k in ('utf8Start', 'utf8End')) or (
                part['utf8Start'] != len(source[:start].encode('utf-8')) or
                part['utf8End'] != len(source[:end].encode('utf-8'))):
            raise ValueError('UTF-8 and character offsets disagree')
        cursor = end
        kind = part.get('kind')
        if kind == 'whitespace':
            if not part['text'].isspace() or part.get('words'):
                raise ValueError('Source content hidden as whitespace')
        elif kind == 'token':
            sentence = part.get('sentence')
            if (not _integer(sentence) or sentence < previous_sentence or sentence < 0 or
                    not isinstance(part.get('words'), list) or not part['words']):
                raise ValueError('Token has no valid sentence or syntax words')
            previous_sentence = sentence
            words = sentences.setdefault(sentence, {})
            if any(not isinstance(word, dict) for word in part['words']):
                raise ValueError('Invalid syntax word')
            if len(part['words']) == 1:
                if (part['words'][0].get('text') != part['text'] or
                        part['words'][0].get('origin') != 'source'):
                    raise ValueError('Single syntax word differs from source token')
            elif any(word.get('origin') != 'derived' for word in part['words']):
                raise ValueError('Multiword expansions must be explicitly derived, not quoted source')
            for word in part['words']:
                index, head = word.get('id'), word.get('head')
                if not (_integer(index) and index > 0 and _integer(head) and head >= 0):
                    raise ValueError('Invalid dependency index')
                if index in words or index == head:
                    raise ValueError('Duplicate or self-dependent syntax word')
                if not all(isinstance(word.get(k), str) and word[k] for k in ('text', 'pos', 'relation')):
                    raise ValueError('Missing syntax word annotation')
                words[index] = word
        else:
            raise ValueError('Unknown source interval kind')
    if cursor != len(source):
        raise ValueError('Unaccounted trailing source')
    if sorted(sentences) != list(range(len(sentences))):
        raise ValueError('Noncontiguous sentence identifiers')
    for words in sentences.values():
        if sorted(words) != list(range(1, len(words) + 1)):
            raise ValueError('Noncontiguous dependency identifiers')
        if sum(word['head'] == 0 for word in words.values()) != 1:
            raise ValueError('Dependency tree needs exactly one root')
        for word in words.values():
            head, visited = word['head'], {word['id']}
            if (head == 0) != (word['relation'] == 'root'):
                raise ValueError('Dependency root label mismatch')
            while head:
                if head in visited or head not in words:
                    raise ValueError('Cyclic or dangling dependency')
                visited.add(head)
                head = words[head]['head']
    if mode == 'nameConstrained':
        baseline = analysis.get('unconstrained')
        constraints = analysis.get('protectedNames')
        if (not isinstance(baseline, dict) or baseline.get('mode') != 'unconstrained' or
                not isinstance(constraints, list) or
                analysis.get('constraintSemanticStatus') != 'requiresIndependentReview' or
                analysis.get('parserLockSha256') != baseline.get('parserLockSha256')):
            raise ValueError('Protected analysis must retain its original analysis and review status')
        expected = protected_token_ranges(baseline, source, constraints)
        actual = [[(p['start'], p['end']) for p in parts
                   if p['kind'] == 'token' and p['sentence'] == sentence]
                  for sentence in range(len(sentences))]
        if actual != expected:
            raise ValueError('Protected analysis changed occurrence constraints')


def _intervals(spans, length):
    positions = set()
    for span in spans:
        if not isinstance(span, (list, tuple)) or len(span) != 2:
            raise ValueError('Invalid mapping interval')
        start, end = span
        if not (_integer(start) and _integer(end) and 0 <= start < end <= length):
            raise ValueError('Mapping interval outside source')
        positions.update(range(start, end))
    return positions


def protected_token_ranges(analysis: dict, source: str, constraints: list[dict]) -> list[list[tuple[int, int]]]:
    """Apply explicit occurrence constraints, never a longest-name heuristic.

    The caller must resolve the registered identity and its source/version.
    This function only checks exact geometry. It cannot certify that a phrase
    really names an institution/person/office. Overlapping alternatives require
    review; they are not silently ordered by name length or declaration order.
    """
    validate_analysis(analysis, source, expected_mode='unconstrained')
    tokens = [p for p in analysis['parts'] if p['kind'] == 'token']
    selected = []
    for constraint in constraints:
        start, end = constraint.get('start'), constraint.get('end')
        _intervals([[start, end]], len(source))
        if not isinstance(constraint.get('reference'), str) or not constraint['reference']:
            raise ValueError('Protected name needs an explicit registration reference')
        if constraint.get('quote') != source[start:end] or not source[start:end].strip():
            raise ValueError('Protected name differs from source occurrence')
        touched = [p for p in tokens if p['start'] < end and start < p['end']]
        if (not touched or len({p['sentence'] for p in touched}) != 1 or
                not (touched[0]['start'] <= start < touched[0]['end']) or
                not (touched[-1]['start'] < end <= touched[-1]['end']) or
                '\n' in source[start:end] or '\r' in source[start:end]):
            raise ValueError('Protected name crosses a sentence or lacks a token occurrence')
        if any(start < b and a < end for a, b in selected):
            raise ValueError('Overlapping protected identities require explicit resolution')
        selected.append((start, end))
    boundaries = {p[k] for p in tokens for k in ('start', 'end')}
    for start, end in selected:
        boundaries = {i for i in boundaries if not start < i < end} | {start, end}
    points = sorted(boundaries)
    sentences = [[] for _ in {p['sentence'] for p in tokens}]
    for start, end in zip(points, points[1:]):
        if source[start:end].isspace():
            continue
        owners = {p['sentence'] for p in tokens if p['start'] < end and start < p['end']}
        if len(owners) != 1:
            raise ValueError('Retokenization crossed sentence boundaries')
        sentences[owners.pop()].append((start, end))
    return sentences


def text_accounting(analysis: dict, source: str, mapped_spans, *, expected_mode: str | None = None) -> dict:
    """Character denominator stays invariant under token regrouping.

    A mapped span is a link supplied by the existing compiled-model inventory,
    not evidence that all meaning in that span has been implemented. Even 100%
    textual accounting cannot set semantic verification to passed.
    """
    validate_analysis(analysis, source, expected_mode=expected_mode)
    mapped = _intervals(mapped_spans, len(source))
    nonspace = {i for i, c in enumerate(source) if not c.isspace()}
    tokens = []
    for part in analysis['parts']:
        if part['kind'] != 'token':
            continue
        chars = set(range(part['start'], part['end']))
        covered = chars & mapped
        tokens.append({'start': part['start'], 'end': part['end'], 'text': part['text'],
                       'mapping': 'mapped' if chars <= mapped else 'partial' if covered else 'unmapped'})
    return {'nonWhitespaceCharacters': len(nonspace), 'mappedCharacters': len(nonspace & mapped),
            'unmappedCharacters': len(nonspace - mapped), 'tokens': tokens,
            'semanticVerdict': 'notEvaluated', 'relationVerdict': 'requiresIndependentReview'}


def component_accounting(analysis: dict, source: str, links: list[dict]) -> dict:
    """Source components and relationships, independently of program design.

    POS/dependencies are parser candidates. A whole-span label is never proof
    that each component or its relationships were represented. No vocabulary
    of laws, institutions or operative words is embedded in this analysis.
    """
    validate_analysis(analysis, source, expected_mode='unconstrained')
    for link in links:
        _intervals([[link['start'],link['end']]],len(source))
        if (source[link['start']:link['end']] != link['quote'] or not link['quote']
                or not link.get('model') or not link.get('mapping')):
            raise ValueError('Component link lacks an exact source occurrence and compiled origin')
    components, nodes = [], {}
    for part in analysis['parts']:
        if part['kind'] != 'token':
            continue
        covering = [i for i,link in enumerate(links) if link['start'] <= part['start'] and part['end'] <= link['end']]
        partial = [i for i,link in enumerate(links) if i not in covering
                   and link['start'] < part['end'] and part['start'] < link['end']]
        direct = [i for i in covering if (links[i]['start'],links[i]['end']) == (part['start'],part['end'])]
        index = len(components)
        components.append({'start':part['start'],'end':part['end'],'text':part['text'],
            'words':[{k:w[k] for k in ('id','text','pos','head','relation','origin')} for w in part['words']],
            'links':covering,'directLinks':direct,'partialLinks':partial,
            'status':'separatelyLinked' if direct else 'wholeSpanOnly' if covering else
                     'partiallyLinkedSegmentationReview' if partial else 'unmapped'})
        for word in part['words']:
            nodes[(part['sentence'],word['id'])] = (index,word)
    relations = []
    for (sentence,word_id),(child,word) in nodes.items():
        if not word['head']:
            continue
        parent,_ = nodes[(sentence,word['head'])]
        if parent == child:
            relations.append({'sentence':sentence,'headWord':word['head'],'dependentWord':word_id,
                'head':parent,'dependent':child,'relation':word['relation'],
                'status':'unresolvedWithinToken'})
            continue  # retain derived structure without fabricating subtoken spans
        a,b=components[parent],components[child]
        distinct = any(i != j for i in a['directLinks'] for j in b['directLinks'])
        relations.append({'sentence':sentence,'headWord':word['head'],'dependentWord':word_id,
            'head':parent,'dependent':child,'relation':word['relation'],
            'status':'endpointsLinkedRelationshipNeedsReview' if distinct else
                     'unmappedEndpoint' if not (a['links'] or a['partialLinks']) or not (b['links'] or b['partialLinks']) else
                     'partialEndpointSegmentationReview' if not a['links'] or not b['links'] else
                     'sharedSpanNeedsDecomposition' if set(a['links']) & set(b['links']) else 'coarseEndpointLinksNeedReview'})
    collapsed = []
    for i,link in enumerate(links):
        touched = [j for j,c in enumerate(components) if i in c['links']]
        substantive = [j for j in touched if any(w['pos'] != 'PUNCT' for w in components[j]['words'])]
        if len(substantive) < 2:
            continue
        independent = {j for j in substantive if any(links[k]['model'] == link['model']
                       for k in components[j]['directLinks'])}
        if len(independent) != len(substantive):
            collapsed.append({'link':i,'components':substantive,
                'status':'wholePhraseNeedsComponentReview',
                'otherModelLinks':sorted({k for j in substantive for k in components[j]['directLinks']
                                         if links[k]['model'] != link['model']}),
                'reason':'Combined representation needs explicit component correspondence; this is not an implementation-error verdict'})
    return {'components':components,'relations':relations,'links':links,'broadMappings':collapsed,
        'confirmedComponentCoverage':None,'confirmedRelationCoverage':None,
        'status':'requiresComponentReview','caseFactApplicability':'outOfScope',
        'implementationCorrectness':'humanReview','legalInterpretation':'humanReview'}


def _model_files(directory: Path) -> dict:
    directory = directory.resolve(strict=True)
    result = {}
    for path in sorted(directory.rglob('*')):
        if path.is_symlink():
            raise ValueError('Model directory cannot contain symlinks')
        if path.is_file():
            result[path.relative_to(directory).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    if 'resources.json' not in result or not any(p.endswith('.pt') for p in result):
        raise ValueError('Model directory is incomplete')
    return result


def model_lock(directory: Path, language: str, package: str, processors: str) -> dict:
    """Explicit setup step only; this does not download or approve a model."""
    return {'schema': SCHEMA, 'backend': 'stanza',
            'versions': {p: importlib.metadata.version(p) for p in ('stanza', 'torch')},
            'configuration': {'language': language, 'package': package, 'processors': processors},
            'files': _model_files(directory)}


class CachedSyntaxBackend:
    """Cache raw parsing only; every model/mapping join is recomputed by callers.

    Cached JSON is data, never executable code or an accepted legal verdict.
    Verify installed assets even on a cache hit. The key includes the parser
    adapter implementation so a new span conversion cannot reuse old output.
    """
    def __init__(self, models: Path, lock: dict, cache: Path, factory=None):
        if lock != model_lock(models, **lock['configuration']):
            raise ValueError('Parser versions or model hashes differ from lock')
        self.lock_digest = digest(json.dumps(lock, sort_keys=True, separators=(',', ':')))
        self.implementation = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        self.cache = cache
        self.factory = factory or (lambda: StanzaBackend(models, lock))
        self.backend = None
        self.hits = self.misses = self.invalid = 0

    def analyze(self, source: str) -> dict:
        key = digest(json.dumps([SCHEMA, 'unconstrained', self.lock_digest,
                                 self.implementation, digest(source)]))
        path = self.cache / (key + '.json')
        if path.is_file():
            try:
                row = json.loads(path.read_text(encoding='utf-8'))
                if not isinstance(row, dict):
                    raise ValueError('Cached analysis must be an object')
                validate_analysis(row, source, expected_mode='unconstrained')
                if row.get('parserLockSha256') != self.lock_digest:
                    raise ValueError('Cached parser lock differs')
            except (ValueError, KeyError, TypeError):
                self.invalid += 1
            else:
                self.hits += 1
                return row
        if self.backend is None:
            self.backend = self.factory()
        row = self.backend.analyze(source)
        validate_analysis(row, source, expected_mode='unconstrained')
        if row.get('parserLockSha256') != self.lock_digest:
            raise ValueError('Parser result differs from locked backend')
        self.misses += 1
        self.cache.mkdir(parents=True, exist_ok=True)
        temporary = path.with_suffix('.tmp')
        temporary.write_text(json.dumps(row, ensure_ascii=False), encoding='utf-8')
        temporary.replace(path)
        return row


class StanzaBackend:
    def __init__(self, directory: Path, lock: dict):
        if type(lock.get('schema')) is not int or lock['schema'] != SCHEMA or lock.get('backend') != 'stanza':
            raise ValueError('Unsupported parser lock')
        config = lock['configuration']
        if set(config) != {'language', 'package', 'processors'}:
            raise ValueError('Unsupported parser configuration')
        if lock != model_lock(directory, **config):
            raise ValueError('Parser versions or model hashes differ from lock')
        # Import only after the lock has been checked. Never download in a check.
        import stanza
        import torch
        torch.set_num_threads(1)
        torch.use_deterministic_algorithms(True)
        self.lock_digest = digest(json.dumps(lock, sort_keys=True, separators=(',', ':')))
        self.directory, self.config = directory, config
        self.constrained_pipeline = None
        self.pipeline = stanza.Pipeline(config['language'], dir=str(directory), package=config['package'],
                                        processors=config['processors'], use_gpu=False,
                                        download_method=None, verbose=False)

    def analyze(self, source: str, protected: list[dict] | None = None) -> dict:
        doc = self.pipeline(source)
        parts, cursor = [], 0

        def add(kind, start, end, **fields):
            parts.append({'kind': kind, 'start': start, 'end': end, 'text': source[start:end],
                          'utf8Start': len(source[:start].encode('utf-8')),
                          'utf8End': len(source[:end].encode('utf-8')), **fields})

        for sentence, sent in enumerate(doc.sentences):
            for token in sent.tokens:
                start, end = token.start_char, token.end_char
                if not (_integer(start) and _integer(end) and cursor <= start < end <= len(source)):
                    raise ValueError('Backend supplied invalid token offsets')
                if token.text != source[start:end]:
                    raise ValueError('Backend changed token text')
                if start > cursor:
                    add('whitespace', cursor, start)
                add('token', start, end, sentence=sentence,
                    words=[{'id': w.id, 'text': w.text, 'pos': w.upos, 'head': w.head,
                            'relation': w.deprel, 'origin': 'source' if len(token.words) == 1 else 'derived'}
                           for w in token.words])
                cursor = end
        if cursor < len(source):
            add('whitespace', cursor, len(source))
        result = {'schema': SCHEMA, 'sourceSha256': digest(source), 'text': source,
                  'parserLockSha256': self.lock_digest, 'mode': 'unconstrained', 'parts': parts}
        validate_analysis(result, source, expected_mode='unconstrained')
        if protected:
            return self._constrained(source, result, protected)
        return result

    def _constrained(self, source, baseline, protected):
        ranges = protected_token_ranges(baseline, source, protected)
        if self.constrained_pipeline is None:
            import stanza
            self.constrained_pipeline = stanza.Pipeline(
                self.config['language'], dir=str(self.directory), package=self.config['package'],
                processors=self.config['processors'], use_gpu=False, download_method=None,
                tokenize_pretokenized=True, verbose=False)
        doc = self.constrained_pipeline([[source[a:b] for a, b in sentence] for sentence in ranges])
        if len(doc.sentences) != len(ranges):
            raise ValueError('Constrained parser changed sentence count')
        parts, cursor = [], 0
        def add(kind, start, end, **fields):
            parts.append({'kind': kind, 'start': start, 'end': end, 'text': source[start:end],
                          'utf8Start': len(source[:start].encode('utf-8')),
                          'utf8End': len(source[:end].encode('utf-8')), **fields})
        for index, (sentence, spans) in enumerate(zip(doc.sentences, ranges)):
            if len(sentence.tokens) != len(spans):
                raise ValueError('Constrained parser changed token count')
            for token, (start, end) in zip(sentence.tokens, spans):
                if token.text != source[start:end]:
                    raise ValueError('Constrained parser changed protected token text')
                if cursor < start:
                    add('whitespace', cursor, start)
                add('token', start, end, sentence=index,
                    words=[{'id': w.id, 'text': w.text, 'pos': w.upos, 'head': w.head,
                            'relation': w.deprel, 'origin': 'source' if len(token.words) == 1 else 'derived'}
                           for w in token.words])
                cursor = end
        if cursor < len(source):
            add('whitespace', cursor, len(source))
        result = {**baseline, 'parts': parts,
                  'mode': 'nameConstrained',
                  'unconstrained': baseline, 'protectedNames': protected,
                  'constraintSemanticStatus': 'requiresIndependentReview'}
        validate_analysis(result, source, expected_mode='nameConstrained')
        return result


def _name_sequence(entry, registry, *, require_source=False):
    """All complete parses constrained by the actual typed mapped multiset.

    Finite input length and strictly nonempty names/joiners ensure termination.
    Keeping multiplicity prevents a duplicate office replacing a missing one.
    This is mention composition; joiners do not determine legal AND/OR.
    """
    from collections import Counter
    from functools import lru_cache
    text = entry['term']
    expected = tuple(sorted(Counter(entry['values']).items()))
    names = [(n['term'], tuple(sorted(Counter(n['values']).items())))
             for n in registry.get('entries', []) if n['term'] and n['values']
             and (not require_source or n['term'] in registry.get('quotation', ''))]
    joiners = [j for j in registry.get('joiners', []) if j]

    @lru_cache(None)
    def parse(offset, remaining):
        left = Counter(dict(remaining))
        for name, meanings in names:
            used = Counter(dict(meanings))
            if not text.startswith(name, offset) or used - left:
                continue
            rest = tuple(sorted((left - used).items()))
            end = offset + len(name)
            if end == len(text) and not rest:
                return True
            if rest and any(text.startswith(j, end) and parse(end + len(j), rest) for j in joiners):
                return True
        return False
    return bool(text and expected and parse(0, expected))


def _name_readings(text, registry):
    """At most two different source-supported readings, before expected values.

    The second distinct reading suffices to require review. Never choose a name
    interpretation because it agrees with the mapping being tested.
    """
    from collections import Counter
    from functools import lru_cache
    names = [n for n in registry.get('entries', []) if n['term'] and n['values']
             and n['term'] in registry.get('quotation', '')]
    joiners = [j for j in registry.get('joiners', []) if j]

    @lru_cache(None)
    def parse(offset):
        readings = set()
        for name in names:
            if not text.startswith(name['term'], offset):
                continue
            end = offset + len(name['term'])
            tails = [()] if end == len(text) else [tail for j in joiners
                     if text.startswith(j, end) for tail in parse(end + len(j))]
            for tail in tails:
                readings.add(tuple(sorted((Counter(name['values']) + Counter(dict(tail))).items())))
                if len(readings) >= 2:
                    return tuple(sorted(readings))
        return tuple(sorted(readings))
    return parse(0) if text else ()


def name_evidence(bindings, key, units):
    """Resolve declared name uses through compiled values and actual dependencies.

    `units` must come from the independently pinned source producer. A spelling
    or POS match alone never establishes identity or authorization. Resolved
    here means traceable name use, not a legally approved name definition.
    """
    def anchor(row):
        return tuple(row.get(k) for k in ('law', 'edition', 'article', 'suffix'))

    def source_present(row):
        if row.get('registration') != 'registered':
            return False
        text = units.get(str(row.get('paragraph')))
        quote = row.get('quotation')
        return bool(text and quote and text.find(quote) >= 0 and text.find(quote) == text.rfind(quote))

    def occurrence(row, term):
        if not source_present(row) or not term:
            return None
        quote = row['quotation']
        start = quote.find(term)
        if start < 0 or start != quote.rfind(term):
            return None
        offset = units[str(row['paragraph'])].find(quote) + start
        return offset, offset + len(term)

    registries = [b for b in bindings if b.get('kind') == 'name_registry']
    local = [b for b in bindings if b.get('directModel') and anchor(b) == tuple(key)]
    actions = [(b, e) for b in local if source_present(b)
               for mapping in b.get('mappedText', []) if mapping.get('semanticRole') == 'action'
               for e in mapping.get('entries', [])]
    definitions, uses = [], []
    for registry in registries:
        if anchor(registry) != tuple(key):
            continue
        for entry in registry.get('entries', []):
            term, values = entry['term'], entry['values']
            shorter = [e['term'] for e in registry['entries']
                       if e['values'] == values and e['term'] != term and e['term'] in term]
            collisions = []
            for model, action in actions:
                # An alias that newly absorbs an explicitly modeled operative
                # phrase conflicts with that role assignment. Internal verbs
                # in a canonical name do not by themselves constitute a finding.
                phrase = action['term']
                name_span = occurrence(registry, term)
                action_span = occurrence(model, phrase)
                if (shorter and phrase and phrase in term and name_span and action_span
                        and model.get('paragraph') == registry.get('paragraph')
                        and name_span[0] <= action_span[0] < action_span[1] <= name_span[1]
                        and any(phrase not in short for short in shorter)):
                    collisions.append({'model': model['declaration'], 'phrase': phrase,
                                       'paragraphStart': action_span[0], 'paragraphEnd': action_span[1]})
            definitions.append({'registry': registry['declaration'], 'term': term,
                'values': values, 'sourceStatus': 'matched' if source_present(registry) and term in registry.get('quotation', '') else 'unresolved',
                'status': 'roleCollision' if collisions else 'requiresNameReview',
                'roleCollisions': collisions})
    for model in local:
        references = set(model.get('meaningReferences', []))
        for mapping in model.get('mappedText', []):
            for entry in mapping.get('entries', []):
                candidates, ambiguous_candidates, candidate_readings = [], set(), {}
                for registry in registries:
                    if registry.get('law') != model.get('law') or registry.get('edition') != model.get('edition'):
                        continue
                    # Generic OrgId domains alone cannot identify an institution.
                    linked = registry['target'] in references
                    typed = (registry.get('nameKind') == 'nominal'
                             and mapping.get('domain') == registry.get('domain'))
                    if not (linked or typed):
                        continue
                    # Parse only the compiled vocabulary's finite name grammar.
                    # No longest-match decision or law-specific joiner table.
                    # The actual typed mapped values must match with multiplicity.
                    readings = _name_readings(entry['term'], registry)
                    if readings:
                        candidates.append(registry)
                        candidate_readings[registry['declaration']] = readings
                        if len(readings) > 1:
                            ambiguous_candidates.add(registry['declaration'])
                row = {'model': model['declaration'], 'mapping': mapping['mapping'],
                       'term': entry['term'], 'values': entry['values'],
                       'candidates': sorted({r['declaration'] for r in candidates})}
                # Do not promote a registry from another article to verified
                # solely because this article's independently pinned text exists.
                verified = [r for r in candidates if anchor(r) == tuple(key) and source_present(r)]
                identities = {(r['target'], r['domain']) for r in verified}
                readings = {reading for r in candidates for reading in candidate_readings[r['declaration']]}
                declared_matches = bool(verified) and all(_name_sequence(entry, r, require_source=True) for r in verified)
                row['unverifiedCandidates'] = sorted(r['declaration'] for r in candidates if r not in verified)
                row['status'] = ('ambiguous' if ambiguous_candidates or len(identities) > 1 or len(readings) > 1 else
                                 'traceable' if len(identities) == 1 and source_present(model)
                                 and declared_matches and entry['term'] in model.get('quotation', '') and not row['unverifiedCandidates'] else 'unresolved')
                uses.append(row)
    return {'definitions': definitions, 'uses': uses,
            'semanticVerdict': 'notEvaluated', 'authorizationVerdict': 'notEvaluated'}


def semantic_facet_links(bindings, key, *, baseline_bindings=None):
    """An interpretation's typed qualifier is separate from its word mapping.

    A missing dependency is a review candidate, unless the same model/facet
    relation was present in an independently supplied baseline. Sharing a
    Reading alone does not mean every aspect requires every qualifier. A present
    dependency alone does not prove expression result flow. The optional
    structural analysis proves only that an assessor application is necessary
    on recognized positive paths, not relevance of the supplied facts.
    """
    local = [b for b in bindings if b.get('directModel') and
             tuple(b.get(k) for k in ('law', 'edition', 'article', 'suffix')) == tuple(key)]
    facets = [b for b in local if b.get('semanticShape') in ('modifierRule', 'designationRule')]
    baseline = {(r['model'], r['facet']) for r in semantic_facet_links(baseline_bindings, key)
                if r['status'] in ('dependencyPresentFlowUnverified', 'positivePathsGuarded', 'returnConstraintUnverified')} if baseline_bindings is not None else set()
    result = []
    for model in local:
        if model.get('semanticShape') != 'judgment':
            continue
        for facet in facets:
            if not model.get('interpretation') or model['interpretation'] != facet.get('interpretation'):
                continue
            linked = facet['declaration'] in model.get('meaningReferences', [])
            lost = (model['declaration'], facet['declaration']) in baseline and not linked
            flow = model.get('resultFlow')
            guarded = (isinstance(flow, dict) and flow.get('mayEstablish') is True
                       and facet['declaration'] in flow.get('requiredFacets', []))
            status = ('positivePathsGuarded' if linked and guarded else
                      'returnConstraintUnverified' if linked and isinstance(flow, dict) else
                      'dependencyPresentFlowUnverified' if linked else
                      'lostFacetDependency' if lost else 'unassociatedFacetRequiresReview')
            result.append({'model': model['declaration'], 'facet': facet['declaration'],
                           'status': status, 'positiveExistence': 'notProven',
                           'caseFactApplicability': 'outOfScope',
                           'implementationCorrectness': 'humanReview',
                           'semanticVerdict': 'partial' if linked else 'unsupported' if lost else 'notEvaluated'})
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--models', type=Path, required=True)
    parser.add_argument('--lock', type=Path, required=True)
    parser.add_argument('--make-lock', action='store_true')
    parser.add_argument('--language', default='zh-hans')
    parser.add_argument('--package', default='default_fast')
    parser.add_argument('--processors', default='tokenize,pos,lemma,depparse')
    parser.add_argument('--source', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args(argv)
    if args.make_lock:
        if args.source or args.output:
            parser.error('--make-lock does not analyze source')
        # A change of model requires an explicit new lock; never overwrite silently.
        with args.lock.open('x', encoding='utf-8') as file:
            json.dump(model_lock(args.models, args.language, args.package, args.processors), file,
                      ensure_ascii=False, indent=2)
            file.write('\n')
        return
    if not args.source or not args.output:
        parser.error('--source and --output are required for analysis')
    raw = args.source.read_bytes()
    source = raw.decode('utf-8')  # no newline translation or Unicode normalization
    backend = StanzaBackend(args.models, json.loads(args.lock.read_text(encoding='utf-8')))
    analysis = backend.analyze(source)
    analysis['inputFileSha256'] = hashlib.sha256(raw).hexdigest()
    args.output.write_text(json.dumps(analysis, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
