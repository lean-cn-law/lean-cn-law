from copy import deepcopy
from pathlib import Path
import sys, unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from project_review_node_interpretations import project

class ReviewReuseEvidence(unittest.TestCase):
    def fixture(self):
        source="test:1982:66:1"
        occurrence=dict(source=source,quotation="甲乙甲",firstToken=0,tokenCount=1,
                        termId="term",declaresTerm=False)
        entry=dict(id="term",term="甲",source="test:1982:2:2",models=[],
                   occurrences=[occurrence,{**occurrence,"firstToken":2}])
        row=dict(source=dict(law="test",edition="1982",articleKey="66",paragraph="1",
                            registration="registered",quotation="甲乙甲"),
                 tree=dict(children=[dict(text="甲",explanation=""),dict(text="乙"),
                                     dict(text="甲",explanation="特殊的手写解释。")]))
        work=dict(sourceRef="clean",groups=[dict(syntaxRows=[row])])
        index=dict(commit="clean",dirty=False,entries=[entry],nodeCompetitionProofs=[])
        return work,index,row
    def test_language_author_and_reprojection(self):
        work,index,row=self.fixture()
        node,_,authored=row["tree"]["children"]
        project(work,index,"zh")
        self.assertIn("复用术语",node["explanation"])
        self.assertEqual(node["generatedReviewExplanation"]["firstToken"],0)
        self.assertEqual(authored["explanation"],"特殊的手写解释。")
        self.assertNotIn("generatedReviewExplanation",authored)
        project(work,index,"en")
        self.assertIn("Reuses the term",node["explanation"])
        project(work,index)
        self.assertEqual(node["explanation"],"")
        project(work,index,"fr")
        node["explanation"]="人工补充"
        project(work,index,"zh")
        self.assertEqual(node["explanation"],"人工补充")

    def test_exact_and_unambiguous(self):
        for fault in ("edition","quote","tree","ambiguous","different_id","declared","missing_metas","duplicate"):
            with self.subTest(fault=fault):
                work,index,row=self.fixture()
                entry=index["entries"][0]
                if fault=="edition": row["source"]["edition"]="2018"
                elif fault=="quote": row["source"]["quotation"]="甲乙甲。"
                elif fault=="tree": row["tree"]["children"][1]["text"]="丙"
                elif fault=="ambiguous":
                    row["tree"]["children"][0]={"children":[row["tree"]["children"][0]]}
                elif fault=="different_id": entry["occurrences"][0]["termId"]="other"
                elif fault=="declared": entry["occurrences"][0]["declaresTerm"]=True
                elif fault=="missing_metas": entry["occurrences"][0].pop("termId")
                elif fault=="duplicate": entry["occurrences"].append(deepcopy(entry["occurrences"][0]))
                project(work,index,"zh")
                self.assertNotIn("generatedReviewExplanation",str(row))

    def test_explicit_fixed_printed_source_only(self):
        work,index,row=self.fixture()
        row["source"]["edition"]="2018"
        index["entries"][0]["occurrences"][0]["printedSources"]=["test:2018:66:1"]
        project(work,index,"en")
        self.assertEqual(row["tree"]["children"][0]["generatedReviewExplanation"]["source"],"test:2018:66:1")
if __name__=="__main__": unittest.main()
