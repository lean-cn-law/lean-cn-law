import copy
import json
import sys
from pathlib import Path
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from review_source_explanations import grammar_review_rows, checked_term_segments, declared_meaning_text
# Sharded discovery imports authoring.test_review_capabilities; direct execution
# has no package. Resolve the same sibling fixture in both modes.
if __package__:
    from .test_review_grammar_integration import fixture, checked_fixture_bundle
else:
    from test_review_grammar_integration import fixture, checked_fixture_bundle


class ReviewCapabilities(unittest.TestCase):
    def test_law_identity_is_not_applicability(self):
        actual={"lawIdentity":{"value":{"registered":{"id":"fixture.law"}}}}
        pending={"lawIdentity":{"value":{"pending":{"customKey":"fixture.law","officialTitle":"fixture title"}}}}
        for lang in ("zh","en","fr"):
            self.assertIn("fixture.law", declared_meaning_text(actual,"lawIdentity",lang))
            self.assertIn("fixture title", declared_meaning_text(pending,"lawIdentity",lang))
            self.assertNotEqual(declared_meaning_text(actual,"lawIdentity",lang),declared_meaning_text(pending,"lawIdentity",lang))
            self.assertIsNone(declared_meaning_text({"lawIdentity":{"value":{"registered":{"id":""}}}},"lawIdentity",lang))

    def test_ordinal_and_century_are_not_quantity_magnitudes(self):
        ordinal={"ordinalIndex":{"value":20}}
        century={"quantityUnit":{"value":"calendarCentury"}}
        magnitude={"quantityMagnitude":{"value":20}}
        for lang in ("zh","en","fr"):
            self.assertIn("20", declared_meaning_text(ordinal,"ordinalIndex",lang))
            self.assertNotEqual(declared_meaning_text(ordinal,"ordinalIndex",lang),
                                declared_meaning_text(magnitude,"quantityMagnitude",lang))
            self.assertIsNotNone(declared_meaning_text(century,"quantityUnit",lang))
            for bad in (0, -1, True, "20"):
                self.assertIsNone(declared_meaning_text({"ordinalIndex":{"value":bad}},"ordinalIndex",lang))

    def test_declared_binding_and_meaning(self):
        _,_,row=fixture()
        row["grammarReview"]["facts"]=[
            dict(kind="declaredBinding",path=[0],targets=[],binding=dict(identity="fixture.id",reference=None)),
            dict(kind="declaredMeaning",mode="enumerationExtent",path=[1,0],targets=[],meaning={"enumerationExtent":{"value":"nonExhaustive"}}),
            dict(kind="declaredMeaning",mode="quantityMagnitude",path=[1,2],targets=[],meaning={"quantityMagnitude":{"value":3}}),
        ]
        checked_fixture_bundle(row)
        for lang, token in [("zh","非穷尽"),("en","non-exhaustive"),("fr","non exhaustif")]:
            result=grammar_review_rows(row,row["grammarReview"],lang)
            self.assertEqual(len(result),3)
            self.assertTrue(any(token in x["text"] for x in result))
            self.assertTrue(all(x["sourceFacts"] for x in result))
            self.assertTrue(any("3" in x["text"] and x["kind"]=="declaredMeaning" for x in result))
            self.assertNotIn("declaredAddress",[x["kind"] for x in result])
        bad=copy.deepcopy(row)
        bad["grammarReview"]["facts"][0]["binding"]["reference"]=dict(kind="object",key="wrong.identity")
        bad["grammarReview"]["facts"][1]["meaning"]={"enumerationExtent":{"value":"fake"}}
        bad["grammarReview"]["facts"][2]["meaning"]={"quantityMagnitude":{"value":True}}
        self.assertEqual(grammar_review_rows(bad,bad["grammarReview"],"zh"),[])

    def test_segmented_reuse_actual_ranges(self):
        _,_,row=fixture()
        reuse=dict(kind="termReuse",termId="fixture.term",term="经济事业",registeredSource="fixture:2018:1:1",quotation="经济和文化事业。",identity="fixture/1/s1",originNode=5,position=dict(corpusId="fixture2018",sha256="b"*64,articleKey="1",path=[1,1]),originSpan=dict(nodeId=5,first=0,stop=7,text="经济和文化事业"),segments=[dict(nodeId=0,first=0,stop=2,text="经济"),dict(nodeId=4,first=5,stop=7,text="事业")])
        self.assertNotIn(reuse["term"],reuse["quotation"])
        self.assertTrue(checked_term_segments(reuse))
        row["grammarReview"]["facts"]=[dict(kind="termReuse",path=[0],targets=[],reuse=reuse)]
        checked_fixture_bundle(row)
        for lang in ("zh","en","fr"):
            result=grammar_review_rows(row,row["grammarReview"],lang)
            self.assertEqual(len(result),1)
            self.assertIn("经济 / 事业",result[0]["text"])
            self.assertEqual(result[0]["sourceFacts"][0]["reuse"]["segments"],reuse["segments"])
        mutations=[lambda f:f["segments"][1].update(first=1),lambda f:f["segments"][1].update(nodeId=0),lambda f:f["segments"][0].update(text="文化"),lambda f:f.update(originNode=4),lambda f:f.update(registeredSource="fixture:1982:1:1")]
        for mutate in mutations:
            bad=copy.deepcopy(row);mutate(bad["grammarReview"]["facts"][0]["reuse"])
            self.assertEqual(grammar_review_rows(bad,bad["grammarReview"],"zh"),[])

    def test_shared_object_occurrence_and_directed_structure(self):
        _,_,row=fixture()
        row["grammarReview"]["facts"]=[dict(kind="coordination",path=[1],targets=[[1,0],[1,2]]),dict(kind="argument",mode="object",path=[1,0],targets=[[0]]),dict(kind="argument",mode="object",path=[1,2],targets=[[0]]),dict(kind="sharedArgument",mode="object",path=[1],targets=[[0],[1,0],[1,2]]),dict(kind="directedAction",path=[1,2],targets=[]),dict(kind="argument",mode="duringEvent",path=[1,2],targets=[[0]])]
        checked_fixture_bundle(row)
        kinds=lambda x:[r["kind"] for r in grammar_review_rows(x,x["grammarReview"],"en")]
        self.assertIn("sharedArgument",kinds(row));self.assertIn("duringEvent",kinds(row))
        bad=copy.deepcopy(row);bad["grammarReview"]["facts"].pop(2)
        self.assertNotIn("sharedArgument",kinds(bad))
        bad=copy.deepcopy(row);bad["grammarReview"]["facts"].pop(4)
        self.assertNotIn("duringEvent",kinds(bad))

    def test_relation_direction_and_temporal_meaning_tags(self):
        actual = {
            "linking": ("succession", "relativeTime", "conditional", "cause", "result", "purpose", "possibleConsequence", "unorderedAddition", "sameEventAddition", "elaboration", "contrast", "disjunction", "rejection", "suggestion", "realManner", "hypotheticalManner"),
            "relationDirection": ("oneWay", "mutual"),
            "viewpoint": ("imperfective", "perfective", "perfect", "prospective"),
            "phase": ("cessation", "inception", "continuation"),
            "lexicalModifier": ("gradualChange", "stagedChange", "persistentProgression", "extendedDuration", "eventualCulmination", "furtherProgression", "approximateExtent", "markedDegree", "increasedRate", "autonomousDetermination", "closeAssociation", "principalFocus", "transformativeCharacter", "evaluativeGreatness", "broadScope", "sacredCharacter", "continuingRelevance", "additiveFocus", "parallelApplication", "unifiedDirection", "substantiveFocus", "grassrootsCharacter", "massCharacter", "selfGovernanceCharacter", "localCharacter"),
            "linguisticModalForce": ("necessity", "weakNecessity", "possibility"),
            "linguisticModalFlavor": ("epistemic", "deontic", "bouletic", "circumstantial"),
            "eventTimeRelation": ("before", "after", "asSoonAs", "when_", "whenever",
                                  "while_", "asLongAs", "until_", "since"),
        }
        for lang in ("zh", "en", "fr"):
            for tag, values in actual.items():
                rendered = [declared_meaning_text({tag: {"value": v}}, tag, lang)
                            for v in values]
                self.assertTrue(all(rendered))
                self.assertEqual(len(set(rendered)), len(values))
                self.assertIsNone(declared_meaning_text({tag: {"value": "unknown"}}, tag, lang))
                self.assertIsNone(declared_meaning_text({tag: {"value": values[0]}}, "orientation", lang))

    def test_extremal_operators_are_distinct_source_descriptions(self):
        values = ("upperExtremum", "lowerExtremum", "comparisonDomain", "comparisonScale",
                  "cohortMember", "partitivePortion")
        for lang in ("zh", "en", "fr"):
            rendered = [declared_meaning_text({"operation": {"value": value}}, "operation", lang)
                        for value in values]
            self.assertTrue(all(rendered))
            self.assertEqual(len(set(rendered)), len(values))
            self.assertIsNone(declared_meaning_text({"operation": {"value": values[0]}}, "quantity", lang))

    def test_all_actual_codec_meanings_not_reclassified(self):
        # Structural type tags, not any legal truth judgments.
        for lang in ("zh","en","fr"):
            self.assertIsNotNone(declared_meaning_text({"modality":{"value":"duty"}},"modality",lang))
            self.assertIsNone(declared_meaning_text({"modality":{"value":"duty"}},"quantity",lang))
            self.assertIsNone(declared_meaning_text({"modality":{"value":"unknown"}},"modality",lang))


if __name__=="__main__": unittest.main()
