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
