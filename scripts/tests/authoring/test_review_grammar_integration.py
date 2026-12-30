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
def fixture():
    row={"source":dict(REFERENCE),"tree":{"children":[leaf("共同"),copy.deepcopy(group)]}}
    row["grammarReview"]={"sourceKey":"fixture:2018:2:1","quotation":REFERENCE["quotation"],
           "shape":shape(row["tree"]),"facts":[
           {"kind":"coordination","path":[1],"targets":[[1,0],[1,2]]},
           {"kind":"sharedAdjunct","path":[0],"mode":"distributive","targets":[[1,0]]},
           {"kind":"sharedAdjunct","path":[0],"mode":"distributive","targets":[[1,2]]}]}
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

    def test_unknown_and_collective_remain_group(self):
        for mode in ("collective","unresolved"):
            work,index,row=fixture()
            row["grammarReview"]["facts"]=[{"kind":"sharedAdjunct","path":[0],"mode":mode,"targets":[[1]]}]
            rows=grammar_review_rows(row,row["grammarReview"],"zh")
            self.assertEqual(len(rows),1)
            self.assertEqual(rows[0]["kind"],mode)
            self.assertIn("前、后",rows[0]["text"])
        self.assertEqual(len(UD_CODES),37)

if __name__=="__main__":
    unittest.main()
