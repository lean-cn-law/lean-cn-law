import copy
import unittest
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from review_source_explanations import shape, grammar_review_rows, UD_CODES
from project_review_node_interpretations import project

leaf=lambda t: {"text":t}
group={"children":[leaf("前"),leaf("、"),leaf("后")]}
REFERENCE={"law":"fixture","articleKey":"2","paragraph":"1",
           "quotation":"共同前、后","edition":"2018","registration":"registered"}
def checked_fixture_bundle(row):
    """Construct test-only occurrence geometry; production comes exclusively from Lean."""
    nodes = {}
    def visit(node,path,offset,next_id):
        first=offset
        if "text" in node:
            offset += len(node["text"])
        else:
            for i,child in enumerate(node["children"]):
                offset,next_id=visit(child,(*path,i),offset,next_id)
        node.update(nodeId=next_id,first=first,stop=offset)
        nodes[path]=next_id
        return offset,next_id+1
    visit(row["tree"],(),0,0)
    bundle=row["grammarReview"]
    bundle["schema"]=2
    bundle["source"]=copy.deepcopy(row["source"])
    for f in bundle["facts"]:
        path=f.get("path")
        if isinstance(path,list) and all(type(i) is int for i in path) and tuple(path) in nodes:
            f["nodeId"]=nodes[tuple(path)]
        targets=f.get("targets")
        if isinstance(targets,list) and all(isinstance(x,list) and all(type(i) is int for i in x)
                                           and tuple(x) in nodes for x in targets):
            f["targetIds"]=[nodes[tuple(x)] for x in targets]


def fixture():
    row={"source":dict(REFERENCE),"tree":{"children":[leaf("共同"),copy.deepcopy(group)]}}
    row["source"].update(identity="fixture/article2/s1",position={"corpusId":"fixture2018","sha256":"a"*64,
                                                   "articleKey":"2","path":[1,1]})
    row["grammarReview"]={"sourceKey":"fixture:2018:2:1","quotation":REFERENCE["quotation"],
           "shape":shape(row["tree"]),"facts":[
           {"kind":"coordination","path":[1],"targets":[[1,0],[1,2]]},
           {"kind":"sharedAdjunct","path":[0],"mode":"distributive","targets":[[1,0]]},
           {"kind":"sharedAdjunct","path":[0],"mode":"distributive","targets":[[1,2]]}]}
    checked_fixture_bundle(row)
    work={"sourceRef":"clean","groups":[{"syntaxRows":[row]}]}
    index={"dirty":False,"commit":"clean","entries":[],"nodeCompetitionProofs":[]}
    return work,index,row

class GrammarProjectionTests(unittest.TestCase):
    def test_all_languages_and_original_source(self):
        work,index,row=fixture()
        original=copy.deepcopy(row)
        for lang, term in [("zh","共同修饰"),("en","Shared modifier"),("fr","Modifieur commun")]:
            project(work,index,lang)
            node=row["tree"]["children"][0]
            self.assertIn(term,node["explanation"])
            self.assertEqual(node["generatedGrammarReview"]["language"],lang)
            self.assertEqual(row["source"],original["source"])
            self.assertEqual(shape(row["tree"]),shape(original["tree"]))
        project(work,index)
        self.assertEqual(row,original)

    def test_special_explanation_wins_and_later_edit_preserved(self):
        work,index,row=fixture()
        node=row["tree"]["children"][0]
        node["explanation"]="作者的特殊解释"
        project(work,index,"zh")
        self.assertEqual(node["explanation"],"作者的特殊解释")
        self.assertNotIn("generatedGrammarReview",node)
        group=row["tree"]["children"][1]
        group["explanation"]="后来作者编辑"
        project(work,index,"en")
        self.assertEqual(group["explanation"],"后来作者编辑")
        self.assertNotIn("generatedGrammarReview",group)

    def test_category_fallback_and_independent_review(self):
        work,index,row=fixture()
        # Equal written tokens can occupy different typed source categories.
        # The existing source bundle, not word spelling, supplies this label.
        row["tree"]["children"][0]["scopeFacets"]=[{"label":"Scope","description":"Independent legal caveat"}]
        row["tree"]["children"][0]["review"]=["Distinct interpretation"]
        row["grammarReview"]["facts"]=[
            {"kind":"syntacticCategory","path":[0],"mode":"NOUN","targets":[]},
            {"kind":"syntacticCategory","path":[1,0],"mode":"VERB","targets":[]},
            {"kind":"syntacticCategory","path":[1,2],"mode":"NOUN","targets":[]},
            {"kind":"declaredMeaning","path":[1,2],"mode":"lexicalModifier","targets":[],
             "meaning":{"lexicalModifier":{"value":"coerciveExecution"}}}]
        checked_fixture_bundle(row)
        for lang, category, manner in [("zh","名词","非权限判断"),("en","noun","not legal authority"),("fr","nom","sans jugement de compétence")]:
            rows=grammar_review_rows(row,row["grammarReview"],lang)
            self.assertEqual(len(rows),3)
            self.assertIn(category,rows[0]["text"])
            self.assertTrue(any(manner in r["text"] for r in rows))
            project(work,index,lang)
            self.assertEqual(row["tree"]["children"][0]["review"],["Distinct interpretation"])
            self.assertEqual(row["tree"]["children"][0]["scopeFacets"][0]["description"],"Independent legal caveat")
            project(work,index)
        forged=copy.deepcopy(row)
        forged["grammarReview"]["facts"][0]["mode"]="unknown"
        self.assertFalse(any(r["path"]==[0] for r in grammar_review_rows(forged,forged["grammarReview"],"en")))
        forged=copy.deepcopy(row)
        f=dict(forged["grammarReview"]["facts"][0],mode="VERB")
        forged["grammarReview"]["facts"].append(f)
        self.assertFalse(any(r["path"]==[0] for r in grammar_review_rows(forged,forged["grammarReview"],"en")))
        forged=copy.deepcopy(row)
        forged["grammarReview"]["facts"][0]["nodeId"]=10000
        self.assertFalse(any(r["path"]==[0] for r in grammar_review_rows(forged,forged["grammarReview"],"en")))

    def test_edition_and_shape_must_match(self):
        work,index,row=fixture()
        row["source"]["edition"]="1982"
        project(work,index,"zh")
        self.assertNotIn("explanation",row["tree"]["children"][0])
        row["source"]["edition"]="2018"
        row["tree"]["children"][1]={"children":[{"children":[leaf("前"),leaf("、")]},leaf("后")]}
        project(work,index,"zh")
        self.assertNotIn("explanation",row["tree"]["children"][0])

    def test_bad_path_and_unknown_dependency_rejected(self):
        work,index,row=fixture()
        row["grammarReview"]["facts"]=[
            {"kind":"coordination","path":[1],"targets":[[0],[1,2]]},
            {"kind":"dependency","path":[0],"mode":"not-real-UD","targets":[]},
            {"kind":"dependency","path":[0],"mode":[],"targets":[]},
            {"kind":"coordination","path":[1],"targets":[None]},
            {"kind":"sharedAdjunct","path":[0],"mode":"distributive","targets":[[5]]}]
        project(work,index,"zh")
        self.assertNotIn("explanation",row["tree"]["children"][0])
        self.assertNotIn("explanation",row["tree"]["children"][1])

    def test_checked_predicate_roles_and_term_reuse(self):
        work,index,row=fixture()
        row["grammarReview"]["facts"]=[
            {"kind":"predicate","path":[0],"targets":[]},
            {"kind":"argument","path":[0],"mode":"object","targets":[[1]]},
            {"kind":"nominalQualifier","path":[1,0],"mode":"amod","targets":[[1,2]]},
            {"kind":"conditionGroup","path":[1],"mode":"not:any","targets":[]},
            {"kind":"termReuse","path":[1,2],"targets":[],
             "reuse":{"kind":"termReuse","termId":"fixture.term","term":"后",
                       "registeredSource":"fixture:2018:1:1","quotation":"定义后","identity":"fixture/1/s1",
                       "originNode":2,"position":{"corpusId":"fixture2018","sha256":"b"*64,
                                                  "articleKey":"1","path":[1,1]}}}]
        checked_fixture_bundle(row)
        for lang, pred, reuse in [("zh","实际谓词","复用术语"),("en","Actual predicate","Reuses the term"),
                                  ("fr","Prédicat effectif","Terme réutilisé")]:
            rows=grammar_review_rows(row,row["grammarReview"],lang)
            self.assertEqual(len(rows),5)
            self.assertTrue(any(r["kind"]=="predicate" and pred in r["text"] for r in rows))
            self.assertTrue(any(r["kind"]=="termReuse" and reuse in r["text"] for r in rows))
        invalid=copy.deepcopy(row)
        invalid["grammarReview"]["facts"][1]["targetIds"]=[invalid["tree"]["children"][0]["nodeId"]]
        self.assertFalse(any(x["kind"]=="object" for x in grammar_review_rows(invalid,invalid["grammarReview"],"zh")))
        invalid=copy.deepcopy(row)
        invalid["grammarReview"]["facts"][-1]["reuse"]["registeredSource"]="fixture:1982:1:1"
        self.assertFalse(any(x["kind"]=="termReuse" for x in grammar_review_rows(invalid,invalid["grammarReview"],"zh")))
        invalid=copy.deepcopy(row)
        invalid["source"]["position"]["sha256"]="c"*64
        self.assertEqual(grammar_review_rows(invalid,invalid["grammarReview"],"zh"),[])
        invalid=copy.deepcopy(row)
        invalid["tree"]["children"][1]["children"][2]["nodeId"]=invalid["tree"]["children"][0]["nodeId"]
        self.assertEqual(grammar_review_rows(invalid,invalid["grammarReview"],"zh"),[])

    def test_shared_predicate_projection_requires_exact_edges(self):
        work,index,row=fixture()
        shared={"kind":"sharedAdjunct","path":[0],"mode":"distributive","basis":"predicateProjection","targets":[[1,0],[1,2]]}
        row["grammarReview"]["facts"]=[
            {"kind":"predicate","path":[1,0],"targets":[]},
            {"kind":"predicate","path":[1,2],"targets":[]},
            {"kind":"argument","path":[1,0],"mode":"modifier","targets":[[0]]},
            {"kind":"argument","path":[1,2],"mode":"modifier","targets":[[0]]},
            shared]
        checked_fixture_bundle(row)
        selected=lambda r,lang: [f for f in grammar_review_rows(r,r["grammarReview"],lang)
                                   if f["kind"]=="distributive"]
        for lang in ("zh","en","fr"):
            generated=selected(row,lang)
            self.assertEqual(len(generated),1)
            self.assertEqual(generated[0]["sourceFacts"],[shared])
            self.assertIn("前",generated[0]["text"])
            self.assertIn("后",generated[0]["text"])
        for failure in ("missing","wrongNode","duplicateTarget","wrongMode","wrongBasis","missingPredicate"):
            bad=copy.deepcopy(row)
            facts=bad["grammarReview"]["facts"]
            if failure=="missing":facts.pop(3)
            elif failure=="wrongNode":facts[3]["targetIds"]=[facts[0]["nodeId"]]
            elif failure=="duplicateTarget":
                facts[-1]["targets"]=[[1,0],[1,0]]
                facts[-1]["targetIds"]=[facts[0]["nodeId"]]*2
            elif failure=="wrongMode":facts[-1]["mode"]="collective"
            elif failure=="wrongBasis":facts[-1]["basis"]="guessed"
            else:facts.pop(1)
            self.assertFalse(any(f["kind"] in ("distributive","collective","unresolved") for f in grammar_review_rows(bad,bad["grammarReview"],"en")))

    def test_member_bound_target_scope_and_single_effective_target(self):
        for count in (1,2):
            with self.subTest(count=count):
                _,_,row=fixture()
                # Actual predicate, object with independent members, and
                # source modifier are separate positions in this fixture.
                row["tree"]={"children":[leaf("限定"),leaf("保护"),copy.deepcopy(group)]}
                row["source"]["quotation"]="限定保护前、后"
                bundle=row["grammarReview"]
                bundle["quotation"]=row["source"]["quotation"]
                bundle["shape"]=shape(row["tree"])
                members=[[2,0],[2,2]][:count]
                shared={"kind":"scopedAdjunct" if count==1 else "sharedAdjunct",
                        "mode":"singleTarget" if count==1 else "distributive",
                        "basis":"targetProjection","path":[0],"targets":members}
                edges=[{"kind":"targetModifier","path":p,"targets":[[0]],"mode":None,
                        "basis":"targetProjection"} for p in members]
                bundle["facts"]=[
                    {"kind":"predicate","path":[1],"targets":[]},
                    {"kind":"argument","mode":"object","path":[1],"targets":[[2]]},
                    {"kind":"targetMembers","path":[1],"targets":members},
                    *edges,shared]
                checked_fixture_bundle(row)
                for fact in [*edges,shared]:
                    fact.update(predicatePath=[1],predicateId=row["tree"]["children"][1]["nodeId"])
                selected=lambda r,l:[f for f in grammar_review_rows(r,r["grammarReview"],l)
                                     if f["kind"] in ("singleTarget","distributive")]
                expected="singleTarget" if count==1 else "distributive"
                for lang in ("zh","en","fr"):
                    result=selected(row,lang)
                    self.assertEqual([r["kind"] for r in result],[expected])
                    self.assertEqual(result[0]["sourceFacts"],[shared])
                    self.assertIn("前",result[0]["text"])
                    self.assertEqual("后" in result[0]["text"],count==2)
                for failure in ("missingEdge","wrongPredicate","wrongMember","wrongObject",
                                "badId","wrongMode","duplicateEdge","wrongRoster"):
                    bad=copy.deepcopy(row)
                    facts=bad["grammarReview"]["facts"]
                    if failure=="missingEdge":facts.pop(3)
                    elif failure=="wrongPredicate":facts[-1]["predicatePath"]=[0]
                    elif failure=="wrongMember":
                        facts[-1]["targets"]=[[2,1]]
                        facts[-1]["targetIds"]=[bad["tree"]["children"][2]["children"][1]["nodeId"]]
                    elif failure=="wrongObject":facts.pop(1)
                    elif failure=="badId":facts[-1]["predicateId"]=-1
                    elif failure=="wrongMode":facts[-1]["mode"]="collective"
                    elif failure=="duplicateEdge":facts.insert(-1,copy.deepcopy(facts[3]))
                    else:facts.pop(2)
                    self.assertEqual(selected(bad,"en"),[])

    def test_unknown_and_collective_remain_group(self):
        for mode in ("collective","unresolved"):
            work,index,row=fixture()
            row["grammarReview"]["facts"]=[{"kind":"sharedAdjunct","path":[0],"mode":mode,"targets":[[1]]}]
            checked_fixture_bundle(row)
            rows=grammar_review_rows(row,row["grammarReview"],"zh")
            self.assertEqual(len(rows),1)
            self.assertEqual(rows[0]["kind"],mode)
            self.assertIn("前、后",rows[0]["text"])
        self.assertEqual(len(UD_CODES),37)

if __name__=="__main__":
    unittest.main()
