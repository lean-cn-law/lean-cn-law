"""Typed source identity controls, independently from translation or law names."""
from pathlib import Path
import sys, unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from review_competition import project_competition

def key(kind,value):
    return [{kind:{"value":value}}]

class ReviewCompetitionTests(unittest.TestCase):
    def fixture(self):
        a,b=key("str","1"),key("num",1)
        source={"identity":"fixture","quotation":"x","position":{"path":[1,1]}}
        ctx={"sourceKey":"fixture:edition:1:2","identity":"other","quotation":"y","position":{"path":[1,2]}}
        return {"source":source,"tree":{"nodeId":0,"first":0,"stop":1,"text":"x"},
                "competitionReview":[{"source":source,"nodeId":0,"first":0,"stop":1,"status":"certified",
                 "declaration":{"classification":{"roster":{"alternatives":[{"key":a,"program":{}},{"key":b,"program":{}}]}}},
                 "pairs":[{"leftIndex":0,"rightIndex":1}],"context":ctx}]}
    def test_distinct_typed_keys_and_exact_source(self):
        row=self.fixture()
        self.assertEqual(project_competition(row,lambda ctx:ctx["quotation"]=="y"),1)
        typed=row["tree"]["typedCompetition"]
        self.assertEqual(len(typed["pairs"]),1)
        self.assertNotEqual(typed["pairs"][0]["left"],typed["pairs"][0]["right"])
    def test_fail_closed(self):
        for edit in (
            lambda e:e.update(nodeId=9), lambda e:e.update(stop=2),
            lambda e:e.update(source={"identity":"unrelated"}),
            lambda e:e.update(pairs=[]),lambda e:e.update(status="unresolved-certificate"),
            lambda e:e["pairs"][0].update(rightIndex=0),
            lambda e:e["pairs"][0].update(leftIndex=True),
            lambda e:e["pairs"][0].update(leftIndex=-1),
            lambda e:e["pairs"][0].update(rightIndex=2),
            lambda e:e["pairs"][0].update(leftIndex="0"),
            lambda e:e.update(pairs=[{"left":"1","right":"1"}]),
            lambda e:e["pairs"].append({"leftIndex":1,"rightIndex":0})):
            row=self.fixture();edit(row["competitionReview"][0])
            with self.assertRaises(ValueError):project_competition(row)
        with self.assertRaises(ValueError):project_competition(self.fixture(),lambda _:False)
    def test_absence_does_not_keep_previous_projection(self):
        row=self.fixture();project_competition(row);row["competitionReview"]=[]
        self.assertEqual(project_competition(row),0)
        self.assertNotIn("typedCompetition",row["tree"])
if __name__=="__main__":unittest.main()
