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
                                           model_lock, StanzaBackend, protected_token_ranges,
                                           name_evidence, semantic_facet_links, component_accounting)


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


class ComponentCoverageTest(unittest.TestCase):
    def setUp(self):
        self.source='freely manage local schools'
        self.analysis=analysis(self.source,['freely',' ','manage',' ','local',' ','schools'])
        words=[p['words'][0] for p in self.analysis['parts'] if p['kind']=='token']
        for word,pos,head,relation in zip(words,['ADV','VERB','ADJ','NOUN'],[2,0,4,2],['advmod','root','amod','obj']):
            word.update(pos=pos,head=head,relation=relation)
        self.whole=dict(start=0,end=len(self.source),quote=self.source,model='Fixture.rule',mapping='Fixture.map')

    def test_full_character_mapping_does_not_confirm_component_coverage(self):
        chars=text_accounting(self.analysis,self.source,[[0,len(self.source)]])
        self.assertEqual(chars['mappedCharacters'],chars['nonWhitespaceCharacters'])
        report=component_accounting(self.analysis,self.source,[self.whole])
        self.assertEqual(len(report['broadMappings']),1)
        self.assertEqual({c['status'] for c in report['components']},{'wholeSpanOnly'})
        self.assertTrue(all(r['status']=='sharedSpanNeedsDecomposition' for r in report['relations']))
        self.assertIsNone(report['confirmedComponentCoverage'])
        self.assertEqual(report['caseFactApplicability'],'outOfScope')

    def test_separate_words_still_do_not_prove_relationship_or_implementation(self):
        links=[self.whole]
        for part in self.analysis['parts']:
            if part['kind']=='token':
                links.append(dict(start=part['start'],end=part['end'],quote=part['text'],
                                  model='Fixture.'+part['text'],mapping='Fixture.words'))
        report=component_accounting(self.analysis,self.source,links)
        self.assertEqual(len(report['broadMappings']),1)
        self.assertTrue(report['broadMappings'][0]['otherModelLinks'])
        same_model=[dict(link,model='Fixture.rule') for link in links]
        self.assertEqual(component_accounting(self.analysis,self.source,same_model)['broadMappings'],[])
        self.assertTrue(all(c['status']=='separatelyLinked' for c in report['components']))
        self.assertTrue(all(r['status']=='endpointsLinkedRelationshipNeedsReview' for r in report['relations']))
        self.assertIsNone(report['confirmedRelationCoverage'])
        self.assertEqual(report['implementationCorrectness'],'humanReview')
        # Mutation of the input itself: omit freely/local, rather than changing expectations.
        fewer=[link for link in links[1:] if link['quote'] in ('manage','schools')]
        missing=component_accounting(self.analysis,self.source,fewer)
        self.assertEqual([c['text'] for c in missing['components'] if c['status']=='unmapped'],['freely','local'])
        self.assertTrue(any(r['status']=='unmappedEndpoint' for r in missing['relations']))

    def test_partial_source_links_are_not_erased_by_tokenization(self):
        source='甲乙';row=analysis(source,[source])
        link=dict(start=0,end=1,quote='甲',model='Fixture.part',mapping='Fixture.words')
        [component]=component_accounting(row,source,[link])['components']
        self.assertEqual(component['partialLinks'],[0])
        self.assertEqual(component['status'],'partiallyLinkedSegmentationReview')

    def test_derived_dependencies_remain_visible_without_fake_source_offsets(self):
        source="can't move";row=analysis(source,["can't",' ','move'])
        row['parts'][0]['words']=[dict(id=1,text='can',pos='AUX',head=3,relation='aux',origin='derived'),
                                  dict(id=2,text='not',pos='PART',head=1,relation='advmod',origin='derived')]
        row['parts'][2]['words']=[dict(id=3,text='move',pos='VERB',head=0,relation='root',origin='source')]
        report=component_accounting(row,source,[])
        inside=[r for r in report['relations'] if r['status']=='unresolvedWithinToken']
        self.assertEqual(len(inside),1)
        self.assertEqual((inside[0]['headWord'],inside[0]['dependentWord']),(1,2))
        self.assertEqual(report['components'][0]['words'][1]['text'],'not')

    def test_registered_or_protected_phrase_cannot_hide_baseline_components(self):
        bad=dict(self.whole,quote='different')
        with self.assertRaises(ValueError): component_accounting(self.analysis,self.source,[bad])
        constrained=copy.deepcopy(self.analysis);constrained['mode']='nameConstrained'
        with self.assertRaises(ValueError): component_accounting(constrained,self.source,[self.whole])
        name=analysis('ExampleBody',['ExampleBody'])
        link=dict(start=0,end=11,quote='ExampleBody',model='Fixture.body',mapping='Fixture.names')
        self.assertEqual(component_accounting(name,'ExampleBody',[link])['broadMappings'],[])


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


    def test_generator_keeps_individual_compiled_mapping_origins(self):
        binding=dict(self.binding,quotation='甲及乙。',mappedText=[dict(mapping='Fixture.whole',terms=['甲及乙。'])])
        report=self.generator.syntax_source_report([binding],{},self.backend)
        [row]=report['articles']
        self.assertEqual(report['scope']['caseFactApplicability'],'outOfScope')
        self.assertEqual(row['componentAccounting']['links'][0]['mapping'],'Fixture.whole')
        self.assertTrue(row['componentAccounting']['broadMappings'])
        self.assertIsNone(row['componentAccounting']['confirmedComponentCoverage'])

    def test_name_resolution_requires_values_edition_and_actual_dependency(self):
        # Synthetic names intentionally share spelling but identify different objects.
        source=dict(registration='registered',law='fixture',edition='v1',article=1,suffix=0,paragraph='1',quotation='alpha acts')
        registry=dict(source,kind='name_registry',declaration='Fixture.names',target='Fixture.identity',
                      nameKind='organization',domain='OrgId',entries=[dict(term='alpha',values=['identity1'])])
        model=dict(source,directModel=True,declaration='Fixture.rule',meaningReferences=['Fixture.identity'],
                   mappedText=[dict(mapping='Fixture.map',domain='OrgId',entries=[dict(term='alpha',values=['identity1'])])])
        key=('fixture','v1',1,0); units={'1':'alpha acts'}
        def uses(rows): return name_evidence(rows,key,units)['uses']
        self.assertEqual(uses([registry,model])[0]['status'],'traceable')
        for changed in (dict(registry,edition='v2'),dict(registry,quotation='missing'),
                        dict(registry,target='Unrelated.identity'),
                        dict(registry,entries=[dict(term='alpha',values=['identity2'])])):
            with self.subTest(changed=changed):
                self.assertEqual(uses([changed,model])[0]['status'],'unresolved')
        homonym=dict(registry,entries=registry['entries']+[dict(term='alpha',values=['identity2'])])
        self.assertEqual(uses([homonym,model])[0]['status'],'ambiguous')
        remote=dict(registry,declaration='Remote.names',article=2)
        self.assertEqual(uses([registry,remote,model])[0]['status'],'unresolved')
        self.assertEqual(uses([registry,dict(model,quotation='acts')])[0]['status'],'unresolved')
        alternate=dict(registry,declaration='Other.words',nameKind='nominal',domain='OrgId',
                       entries=[dict(term='alpha',values=['identity2'])])
        nominal=dict(registry,nameKind='nominal')
        self.assertEqual(uses([nominal,alternate,model])[0]['status'],'ambiguous')
        self.assertEqual(uses([dict(registry,registration='pending'),model])[0]['status'],'unresolved')
        self.assertEqual(uses([registry,dict(model,registration='pending')])[0]['status'],'unresolved')
        unknown=dict(registry);unknown.pop('registration')
        self.assertEqual(uses([unknown,model])[0]['status'],'unresolved')
        no_dependency=dict(model,meaningReferences=[])
        self.assertEqual(uses([registry,no_dependency])[0]['status'],'unresolved')
        absent=name_evidence([model],key,units)
        self.assertEqual(absent['uses'][0]['status'],'unresolved')
        self.assertEqual(absent['semanticVerdict'],'notEvaluated')
        absent_name=dict(registry,quotation='acts',entries=[dict(term='alpha',values=['identity1'])])
        self.assertEqual(uses([absent_name,model])[0]['status'],'unresolved')
        overlapping=dict(registry,quotation='aa')
        self.assertEqual(name_evidence([overlapping,model],key,{'1':'aaa'})['definitions'][0]['sourceStatus'],'unresolved')
        other=dict(registry,declaration='Other.names',target='Other.identity')
        ambiguous=dict(model,meaningReferences=['Fixture.identity','Other.identity'])
        self.assertEqual(uses([registry,other,ambiguous])[0]['status'],'ambiguous')

    def test_unused_alias_cannot_silently_absorb_an_explicit_action(self):
        source=dict(registration='registered',law='fixture',edition='v1',article=1,suffix=0,paragraph='1',quotation='body elects alpha')
        registry=dict(source,kind='name_registry',declaration='Fixture.names',target='Fixture.namesModel',
                      entries=[dict(term='alpha',values=['office']),dict(term='body elects alpha',values=['office'])])
        action=dict(source,directModel=True,declaration='Fixture.action',mappedText=[dict(
                    mapping='Fixture.actions',semanticRole='action',entries=[dict(term='body elects',values=['elect'])])])
        key=('fixture','v1',1,0);units={'1':'body elects alpha'}
        report=name_evidence([registry,action],key,units)
        self.assertEqual([d['status'] for d in report['definitions']],['requiresNameReview','roleCollision'])
        # No consumer uses the broad alias: the definition itself is examined.
        self.assertEqual(report['definitions'][1]['roleCollisions'][0]['model'],'Fixture.action')
        no_evidence=name_evidence([dict(registry,quotation='missing'),action],key,units)
        self.assertFalse(any(d['roleCollisions'] for d in no_evidence['definitions']))
        # An internal verb in the canonical name cannot alone prove abuse.
        canonical=dict(registry,entries=[dict(term='elects alpha',values=['office'])])
        self.assertEqual(name_evidence([canonical,action],key,units)['definitions'][0]['status'],'requiresNameReview')

    def test_same_words_at_separate_source_occurrences_do_not_collide(self):
        source=dict(registration='registered',law='fixture',edition='v1',article=1,suffix=0,paragraph='1')
        registry=dict(source,kind='name_registry',declaration='Fixture.names',target='Fixture.model',
                      quotation='named acts alpha',entries=[dict(term='alpha',values=['office']),
                      dict(term='acts alpha',values=['office'])])
        action=dict(source,directModel=True,declaration='Fixture.action',quotation='body acts alpha',
                    mappedText=[dict(mapping='Fixture.map',semanticRole='action',
                    entries=[dict(term='acts alpha',values=['act'])])])
        report=name_evidence([registry,action],('fixture','v1',1,0),
                             {'1':'body acts alpha; named acts alpha'})
        self.assertFalse(any(d['roleCollisions'] for d in report['definitions']))

    def test_nominal_sequences_preserve_values_and_multiplicity(self):
        from verification.syntax_analysis import _name_sequence
        registry=dict(entries=[dict(term='alpha',values=['a']),dict(term='beta',values=['b'])],joiners=['+','/'])
        for text in ('alpha+beta','beta/alpha'):
            self.assertTrue(_name_sequence(dict(term=text,values=['a','b']),registry))
        for text in ('alpha+alpha','alpha','alpha acts beta','alpha+beta+'):
            self.assertFalse(_name_sequence(dict(term=text,values=['a','b']),registry))
        self.assertFalse(_name_sequence(dict(term='alpha+beta',values=['a','b']),dict(registry,joiners=[])))
        self.assertFalse(_name_sequence(dict(term='alpha+beta',values=['a']),registry))

    def test_modifier_word_mapping_does_not_prove_result_consumption(self):
        source=dict(law='fixture',edition='v1',article=1,suffix=0)
        reading=dict(source='pinned',conclusion='A qualified action',externalFacts=['owner'])
        facet=dict(source,directModel=True,declaration='Fixture.qualifier',semanticShape='modifierRule',interpretation=reading)
        rule=dict(source,directModel=True,declaration='Fixture.rule',semanticShape='judgment',interpretation=reading,
                  meaningReferences=['Fixture.qualifier'])
        key=('fixture','v1',1,0)
        self.assertEqual(semantic_facet_links([facet,rule],key)[0]['status'],'dependencyPresentFlowUnverified')
        # Actual input mutations: dropped qualifier and hard-coded result both lose the dependency.
        for mutation in (dict(rule,meaningReferences=[]),dict(rule,meaningReferences=['FactStatus.established'])):
            self.assertEqual(semantic_facet_links([facet,mutation],key)[0]['status'],'unassociatedFacetRequiresReview')
            self.assertEqual(semantic_facet_links([facet,mutation],key,baseline_bindings=[facet,rule])[0]['status'],'lostFacetDependency')
        constrained=dict(rule,resultFlow=dict(mayEstablish=True,opaque=True,requiredFacets=['Fixture.qualifier']))
        self.assertEqual(semantic_facet_links([facet,constrained],key)[0]['status'],'positivePathsGuarded')
        for changed in (dict(constrained,resultFlow=dict(mayEstablish=True,opaque=False,requiredFacets=[])),
                        dict(constrained,resultFlow=dict(mayEstablish=False,opaque=False,requiredFacets=['Fixture.qualifier']))):
            row=semantic_facet_links([facet,changed],key)[0]
            self.assertEqual(row['status'],'returnConstraintUnverified')
            self.assertEqual(row['positiveExistence'],'notProven')
            self.assertEqual(row['caseFactApplicability'],'outOfScope')
        # Same article with a genuinely distinct interpretation is not automatically the same rule.
        unrelated=dict(rule,interpretation=dict(reading,conclusion='A different aspect'))
        self.assertEqual(semantic_facet_links([facet,unrelated],key),[])
        self.assertEqual(semantic_facet_links([dict(facet,edition='v2'),rule],key),[])


class CompiledModifierMutationTest(unittest.TestCase):
    def test_real_qualifier_model_rejects_both_constant_mutations(self):
        """Actual 2018 model, not an independent reconstruction of its answer."""
        import subprocess
        root = pathlib.Path(__file__).resolve().parents[2]
        module = 'CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousEconomyCulture'
        subprocess.run(['lake','build',module],cwd=root,check=True,capture_output=True,text=True)
        original = root.joinpath(*module.split('.')).with_suffix('.lean').read_text(encoding='utf-8')
        body = ('  CnLaw.Semantics.Shared.ActionManners.qualify (some autonomousManagementRule.expected) .manage .autonomous\n'
                '    ((cultureFieldAuthority area kind field localScope).and actualRole) facts')
        self.assertEqual(original.count(body),1,'Update the audited mutation when this actual model changes')
        with tempfile.TemporaryDirectory() as tmp:
            source = pathlib.Path(tmp)/'Mutation.lean'
            source.write_text(original,encoding='utf-8')
            positive = subprocess.run(['lake','env','lean',str(source)],cwd=root,capture_output=True,text=True)
            self.assertEqual(positive.returncode,0,positive.stdout+positive.stderr)
            for constant in ('.established','.undetermined'):
                source.write_text(original.replace(body,'  '+constant),encoding='utf-8')
                result = subprocess.run(['lake','env','lean',str(source)],cwd=root,capture_output=True,text=True)
                self.assertNotEqual(result.returncode,0,'A constant model must fail the original regressions')
                self.assertIn('error:',result.stdout)
                self.assertNotIn('unknown',result.stdout+result.stderr)


    def test_real_modifier_word_mapping_rejects_rule_label_drift(self):
        """Independent literal mapping must disagree if the runtime rule drifts."""
        import subprocess
        root = pathlib.Path(__file__).resolve().parents[2]
        module = 'CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousEconomyCulture'
        subprocess.run(['lake','build',module],cwd=root,check=True,capture_output=True,text=True)
        original=root.joinpath(*module.split('.')).with_suffix('.lean').read_text(encoding='utf-8')
        rule='⟨.manage,.autonomous,CnLaw.Semantics.Shared.ActionManners.ownerMatches⟩'
        self.assertIn(rule,original)
        with tempfile.TemporaryDirectory() as tmp:
            source=pathlib.Path(tmp)/'QualifierMutation.lean'
            source.write_text(original.replace(rule,rule.replace('.autonomous','.free'),1),encoding='utf-8')
            result=subprocess.run(['lake','env','lean',str(source)],cwd=root,capture_output=True,text=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn('error:',result.stdout)
            self.assertIn('Manner.free',result.stdout)
            # The broad source phrase is unchanged. Failure must include the
            # independent mapping's coverage proof, not only a later theorem.
            self.assertIn("field 'complete'",result.stdout)
            self.assertIn('LegalModel.EnumerationMapping',result.stdout)
            self.assertNotIn('unknown',result.stdout+result.stderr)


if __name__=='__main__':unittest.main()
