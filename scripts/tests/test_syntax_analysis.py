"""Parser-neutral source geometry tests, without neural downloads or legal claims."""
import copy
import hashlib
import json
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch, Mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from verification.syntax_analysis import (digest, validate_analysis, text_accounting,
                                           model_lock, StanzaBackend, protected_token_ranges)


def analysis(text, pieces):
    parts = []; cursor = 0; index = 0
    for piece in pieces:
        start, end = cursor, cursor + len(piece)
        cursor = end
        part = dict(start=start, end=end, text=piece,
                    utf8Start=len(text[:start].encode()), utf8End=len(text[:end].encode()))
        if piece.isspace():
            part['kind'] = 'whitespace'
        else:
            index += 1
            part.update(kind='token', sentence=0,
                        words=[dict(id=index, text=piece, origin='source', pos='X', head=0 if index==1 else 1,
                                    relation='root' if index==1 else 'dep')])
        parts.append(part)
    return dict(schema=1, mode='unconstrained', sourceSha256=digest(text), text=text, parts=parts)


class SyntaxAnalysisTest(unittest.TestCase):
    def test_unicode_offsets_newlines_and_punctuation_are_preserved(self):
        source = '甲𠀀，\r\n乙。'
        row = analysis(source, ['甲𠀀', '，', '\r\n', '乙', '。'])
        validate_analysis(row, source)
        report = text_accounting(row, source, [[0,2], [5,6]])
        self.assertEqual(report['nonWhitespaceCharacters'], 5)
        self.assertEqual(report['mappedCharacters'], 3)
        self.assertEqual(report['semanticVerdict'], 'notEvaluated')
        self.assertEqual(report['relationVerdict'], 'requiresIndependentReview')

    def test_real_artifact_mutations_fail_against_independent_input(self):
        source='甲及乙。'; original=analysis(source,list(source))
        def edits():
            return [
                lambda r:r['parts'].pop(1),
                lambda r:r['parts'][1].update(start=0),
                lambda r:r['parts'][0].update(text='X'),
                lambda r:r['parts'][0]['words'][0].update(text='伪造的词'),
                lambda r:r['parts'][0].update(words=[None]),
                lambda r:r['parts'][0].update(utf8End=1),
                lambda r:r['parts'][0].update(kind='whitespace',words=[]),
                lambda r:r.update(text='别的原文',sourceSha256=digest('别的原文')),
                lambda r:r['parts'][0]['words'][0].update(head=99),
                lambda r:(r['parts'][1]['words'][0].update(head=3),
                          r['parts'][2]['words'][0].update(head=2)),
            ]
        for edit in edits():
            row=copy.deepcopy(original);edit(row)
            with self.subTest(row=row), self.assertRaises(ValueError): validate_analysis(row,source)

    def test_empty_whitespace_and_bad_ranges_never_prove_coverage(self):
        for text,pieces in [('',[]),(' \n',[' \n'])]:
            row=analysis(text,pieces)
            self.assertEqual(text_accounting(row,text,[])['semanticVerdict'],'notEvaluated')
        row=analysis('甲乙',['甲','乙'])
        for spans in ([[0,3]], [[1,0]], [[True,2]], [[-1,1]], [[0,0]]):
            with self.subTest(spans=spans),self.assertRaises(ValueError):text_accounting(row,'甲乙',spans)

    def test_split_merge_and_duplicate_links_do_not_change_denominator(self):
        source='甲及乙。'
        split=analysis(source,list(source))
        merged=analysis(source,[source])
        a=text_accounting(split,source,[[0,1],[2,3]])
        b=text_accounting(merged,source,[[0,1],[2,3],[0,1]])
        for key in ('nonWhitespaceCharacters','mappedCharacters','unmappedCharacters'):
            self.assertEqual(a[key],b[key])
        self.assertEqual(b['tokens'][0]['mapping'],'partial')
        self.assertEqual(text_accounting(merged,source,[[0,len(source)]])['semanticVerdict'],'notEvaluated')

    def test_parser_lock_detects_changed_weights_and_versions_before_loading(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory=pathlib.Path(tmp)
            (directory/'resources.json').write_text('{}')
            model=directory/'model.pt';model.write_bytes(b'fixture weights')
            with patch('verification.syntax_analysis.importlib.metadata.version',return_value='fixture'):
                lock=model_lock(directory,'language','package','tokenize')
                model.write_bytes(b'changed weights')
                with self.assertRaisesRegex(ValueError,'hashes differ'):StanzaBackend(directory,lock)
                model.write_bytes(b'fixture weights')
                changed=copy.deepcopy(lock);changed['versions']['stanza']='other'
                with self.assertRaisesRegex(ValueError,'hashes differ'):StanzaBackend(directory,changed)
            self.assertEqual(json.loads(json.dumps(lock)),lock)

    def test_protected_occurrence_can_split_and_join_baseline_tokens(self):
        source='甲乙丙。'; row=analysis(source,['甲乙','丙','。'])
        name=dict(start=1,end=3,quote='乙丙',reference='Fixture.identityNames')
        self.assertEqual(protected_token_ranges(row,source,[name]),[[(0,1),(1,3),(3,4)]])
        for edit in (dict(name,quote='其他名称'),dict(name,reference=''),dict(name,end=5)):
            with self.subTest(edit=edit),self.assertRaises(ValueError):
                protected_token_ranges(row,source,[edit])
        overlapping=dict(start=0,end=2,quote='甲乙',reference='Fixture.otherNames')
        with self.assertRaisesRegex(ValueError,'Overlapping'):
            protected_token_ranges(row,source,[name,overlapping])

    def test_protected_phrase_is_not_legal_approval_and_cannot_hide_baseline(self):
        source='甲决定乙。'; baseline=analysis(source,list(source))
        name=dict(start=0,end=len(source),quote=source,reference='Fixture.unreviewedClaim')
        constrained=analysis(source,[source])
        constrained.update(mode='nameConstrained',unconstrained=baseline,protectedNames=[name],
                           constraintSemanticStatus='requiresIndependentReview')
        validate_analysis(constrained,source)
        self.assertEqual(text_accounting(constrained,source,[[0,len(source)]])['semanticVerdict'],'notEvaluated')
        broken=copy.deepcopy(constrained)
        broken.pop('unconstrained');broken.pop('protectedNames')
        with self.assertRaisesRegex(ValueError,'retain'):validate_analysis(broken,source)
        broken.pop('constraintSemanticStatus');broken['mode']='unconstrained'
        with self.assertRaisesRegex(ValueError,'caller expectation'):
            validate_analysis(broken,source,expected_mode='nameConstrained')
        broken=copy.deepcopy(constrained);broken.pop('unconstrained')
        with self.assertRaisesRegex(ValueError,'retain'):validate_analysis(broken,source)
        broken=copy.deepcopy(constrained);broken['constraintSemanticStatus']='approved'
        with self.assertRaisesRegex(ValueError,'retain'):validate_analysis(broken,source)
        broken=copy.deepcopy(constrained);broken['protectedNames'][0]['end']-=1
        with self.assertRaises(ValueError):validate_analysis(broken,source)


class IndependentSyntaxSourceTest(unittest.TestCase):
    def setUp(self):
        from generation import build_norm_verify as generator
        self.generator=generator
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=pathlib.Path(self.tmp.name).resolve()
        self.corpus=self.root/'corpus'/'fixture';self.corpus.mkdir(parents=True)
        self.source=self.corpus/'edition.txt'
        self.source.write_bytes('第一条\u3000甲及乙。\n'.encode())
        self.manifest=self.corpus/'sources.json'
        self.entry=dict(law_id='fixture',edition='v1',kind='consolidated_edition',file='edition.txt',
                        body_sha256=hashlib.sha256(self.source.read_bytes()).hexdigest())
        self.manifest.write_text(json.dumps([self.entry]))
        for module in ('generation.build_norm_verify','verification.check_semantics_conformance'):
            p=patch(module+'.ROOT',self.root);p.start();self.addCleanup(p.stop)
        self.binding=dict(directModel=True,registration='registered',law='fixture',title='fixture',
                          edition='v1',article=1,suffix=0,paragraph='1',module='Fixture.Model',
                          declaration='Fixture.Model.rule',quotation='模型自带引文。',mappedText=[])
        self.backend=Mock()
        self.backend.analyze.side_effect=lambda text:analysis(text,list(text))

    def test_existing_corpus_without_norm_uses_independent_text_not_model_quote(self):
        report=self.generator.syntax_source_report([self.binding],{},self.backend)
        self.backend.analyze.assert_called_once_with('甲及乙。')
        row=report['articles'][0]
        self.assertEqual(row['status'],'analyzed')
        self.assertEqual(row['textAccounting']['mappedCharacters'],0)
        self.assertEqual(row['semanticVerdict'],'notEvaluated')
        self.assertEqual(row['sourceFileSha256'],self.entry['body_sha256'])
        self.assertEqual(row['sourceStart'],4)

    def test_missing_wrong_and_duplicate_editions_do_not_choose_latest(self):
        for edition in ('missing','v2'):
            report=self.generator.syntax_source_report([dict(self.binding,edition=edition)],{},self.backend)
            self.assertEqual(report['articles'][0]['status'],'independentSourceUnavailable')
        self.manifest.write_text(json.dumps([self.entry,self.entry]))
        report=self.generator.syntax_source_report([self.binding],{},self.backend)
        self.assertEqual(report['articles'][0]['status'],'independentSourceUnavailable')
        self.backend.analyze.assert_not_called()

    def test_tampered_corpus_fails_before_parser_and_pending_id_stays_pending(self):
        self.source.write_text('第一条\u3000改写后的正文。\n')
        with self.assertRaisesRegex(ValueError,'digest mismatch'):
            self.generator.syntax_source_report([self.binding],{},self.backend)
        self.backend.analyze.assert_not_called()
        report=self.generator.syntax_source_report([dict(self.binding,registration='pending')],{},self.backend)
        self.assertEqual(report['articles'],[])
        self.assertEqual(report['pendingSources'][0]['status'],'registrationPending')

    def test_normalized_body_cannot_point_to_another_raw_article(self):
        self.source.write_bytes('第一条\u3000甲。\r\n乙。\r\n第二条\u3000甲。\n乙。\n'.encode())
        self.entry['body_sha256']=hashlib.sha256(self.source.read_bytes()).hexdigest()
        self.manifest.write_text(json.dumps([self.entry]))
        report=self.generator.syntax_source_report([self.binding],{},self.backend)
        self.assertEqual(report['articles'][0]['status'],'sourceLayoutRequiresReview')
        self.backend.analyze.assert_not_called()

    def test_identical_text_in_two_articles_keeps_exact_address(self):
        self.source.write_bytes('第一条\u3000甲及乙。\n第二条\u3000甲及乙。\n'.encode())
        self.entry['body_sha256']=hashlib.sha256(self.source.read_bytes()).hexdigest()
        self.manifest.write_text(json.dumps([self.entry]))
        report=self.generator.syntax_source_report([self.binding,dict(self.binding,article=2)],{},self.backend)
        a,b=report['articles']
        self.assertEqual((a['status'],b['status']),('analyzed','analyzed'))
        self.assertLess(a['sourceStart'],b['sourceStart'])
        self.assertEqual((a['key'][2],b['key'][2]),(1,2))

    def test_overlapping_quote_occurrences_never_credit_first_match(self):
        self.source.write_bytes('第一条\u3000哈哈哈。\n'.encode())
        self.entry['body_sha256']=hashlib.sha256(self.source.read_bytes()).hexdigest()
        self.manifest.write_text(json.dumps([self.entry]))
        binding=dict(self.binding,quotation='哈哈',mappedText=[dict(terms=['哈哈'])])
        report=self.generator.syntax_source_report([binding],{},self.backend)
        row=report['articles'][0]
        self.assertEqual(row['status'],'analyzed')
        self.assertEqual(row['textAccounting']['mappedCharacters'],0)
        self.assertEqual(len(row['unresolvedMappingLocations']),1)


if __name__=='__main__':unittest.main()
