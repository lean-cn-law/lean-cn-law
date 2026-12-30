import copy
import sys
from pathlib import Path
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from review_source_explanations import definition_trace_text, grammar_review_rows
# Sharded discovery imports this test as part of authoring; direct execution
# has no package. Both use the same sibling fixture.
if __package__:
    from .test_review_grammar_integration import fixture, checked_fixture_bundle
else:
    from test_review_grammar_integration import fixture, checked_fixture_bundle


class DefinitionOriginReview(unittest.TestCase):
    def trace(self):
        return [dict(owner="citing",name="citing.alias",kind="unchangedAlias",target="definition.value",targetOwner="definition",system=None,selectedEvidence=None),dict(owner="definition",name="definition.value",kind="atom",target=None,targetOwner=None,system=None,selectedEvidence=None)]

    def test_retired_source_never_invented(self):
        _,_,row=fixture();trace=self.trace()
        row["grammarReview"]["facts"]=[dict(kind="definitionOrigin",path=[0],targets=[],definitionTrace=trace)]
        checked_fixture_bundle(row)
        for lang,word in [("zh","未证实"),("en","not established"),("fr","non établie")]:
            result=grammar_review_rows(row,row["grammarReview"],lang)
            self.assertEqual(len(result),1)
            self.assertIn(word,result[0]["text"])
            self.assertEqual(result[0]["sourceFacts"][0]["definitionTrace"],trace)
        self.assertIsNone(definition_trace_text([trace[0]],row["source"],"en"))
        bad=copy.deepcopy(trace);bad[1]["owner"]="same-spelling-wrong-owner"
        self.assertIsNone(definition_trace_text(bad,row["source"],"en"))

    def test_selected_origin_and_wrong_owner_edition(self):
        _,_,row=fixture();checked_fixture_bundle(row);trace=self.trace()
        proof=dict(sourceKey="fixture:2018:2:1",identity="definition",quotation="same words",name="definition.value",nodeId=0,first=0,stop=4,position=dict(corpusId="fixture2018",sha256="b"*64,articleKey="2",path=[1,1]))
        trace[1]["selectedEvidence"]=proof
        self.assertIn("fixture:2018:2:1",definition_trace_text(trace,row["source"],"en"))
        for mutation in [lambda p:p.update(identity="citing"),lambda p:p.update(sourceKey="fixture:1982:2:1"),lambda p:p.update(stop=100),lambda p:p["position"].update(articleKey="3")]:
            bad=copy.deepcopy(trace);mutation(bad[1]["selectedEvidence"])
            self.assertIsNone(definition_trace_text(bad,row["source"],"en"))
        cited=[dict(owner="citing",name="citing.ref",kind="citation",target="definition.term",targetOwner="definition",system=None,selectedEvidence=proof)]
        self.assertIn("source citation",definition_trace_text(cited,row["source"],"en"))
        bad=copy.deepcopy(cited);bad[0]["selectedEvidence"]["identity"]="wrong"
        self.assertIsNone(definition_trace_text(bad,row["source"],"en"))
        bad=copy.deepcopy(cited);bad[0]["selectedEvidence"]=None
        self.assertIsNone(definition_trace_text(bad,row["source"],"en"))

if __name__=='__main__':unittest.main()
