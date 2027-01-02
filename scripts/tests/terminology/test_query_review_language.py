import io,json,subprocess,sys,tempfile,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
import query_terminology as q
from term_binding_index import build
class ReviewOutputTest(unittest.TestCase):
    def test_existing_lookup_and_export(self):
        origin="cn_01_001:1982-12-04:2:2"
        occurrence={"source":"cn_01_001:2018-03-11:57:1","quotation":"全国人民代表大会是最高国家权力机关。",
                    "firstToken":0,"tokenCount":1,"termId":"powerOrgans.npcTerm","declaresTerm":False}
        owner={"id":"powerOrgans.npcTerm","term":"全国人民代表大会","source":origin,"quotation":"人民行使国家权力的机关…",
                "firstToken":0,"tokenCount":1,"models":[],"recordedWindows":[],
                "occurrences":[occurrence,{**occurrence,"termId":"different"},
                               {**occurrence,"declaresTerm":True},
                               {k:v for k,v in occurrence.items() if k not in {"termId","declaresTerm"}}]}
        raw=io.StringIO("".join(json.dumps(x,ensure_ascii=False)+"\n" for x in [
            {"section":"entries"},{"record":owner},{"section":"lexicalDefinitions"},
            {"section":"fieldReferences"},{"section":"nodeCompetitionProofs"}]))
        sink=io.StringIO()
        q.write_terminology_exchange(raw,sink,"a"*40,False,["CnLaw"])
        index=json.loads(sink.getvalue())
        self.assertEqual(index["entries"][0]["occurrences"][0]["termId"],owner["id"])
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/"index.json";path.write_text(sink.getvalue(),encoding="utf-8")
            def run(*args):
                return json.loads(subprocess.check_output([sys.executable,str(ROOT/"query_terminology.py"),"--index",str(path),owner["term"],*args],encoding="utf-8"))
            default=run()
            self.assertEqual(default,q.lookup(index,owner["term"]))
            for language,fragment in (("zh","复用术语"),("en","Reuses the term"),("fr","Terme réutilisé")):
                result=run("--review-language",language)
                self.assertEqual(result["reviewLanguage"],language)
                rows=result["matches"][0]["occurrences"]
                self.assertIn(fragment, rows[0]["reviewExplanation"])
                self.assertIn(origin,rows[0]["reviewExplanation"])
                self.assertTrue(all("reviewExplanation" not in row for row in rows[1:]))
                rows[0].pop("reviewExplanation")
                result.pop("reviewLanguage")
                self.assertEqual(result,default)
            database=Path(d)/"index.sqlite"
            build(path,database,"a"*40)
            for args in [[],["--review-language","zh"],["--review-language","en"],
                         ["--page","2","--page-size","1","--review-language","fr"],
                         ["--law","cn_01_001","--review-language","zh"]]:
                actual=json.loads(subprocess.check_output([sys.executable,str(ROOT/"query_terminology.py"),
                    "--index",str(database),"--require-full-at","a"*40,owner["term"],*args],encoding="utf-8"))
                self.assertEqual(actual,run(*args))
            page=run("--page","2","--page-size","1","--review-language","zh")
            self.assertNotIn("reviewExplanation",page["matches"][0]["occurrences"][0])
if __name__=="__main__": unittest.main()
