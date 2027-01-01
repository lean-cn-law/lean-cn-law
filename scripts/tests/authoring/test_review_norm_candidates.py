"""Fail-closed independent Norm role/source/custody without new legal fixtures."""
from copy import deepcopy
from pathlib import Path
import sys, unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from review_norm_candidates import validate_norm_rows,validate_workbench_norm
from review_norm_provider import select_provider,descriptor

class ReviewNormCandidateTests(unittest.TestCase):
    def fixture(self):
        from types import SimpleNamespace
        p=SimpleNamespace(law="fixture",edition="v",effective="registered-start",sha256="a"*64)
        src={"law":"fixture","edition":"v","registration":"registered","identity":"owner","quotation":"x","position":{"path":[1,1]}}
        n={"kind":"right","who":"a","what":"b","conditions":[],"exceptions":[],"when":"","amount":"","scope":"","quote":"x","refs":[]}
        return p,{"source":src,"normSourceCandidates":{"source":deepcopy(src),"status":"exact-source-candidates",
            "nationalSourceDigest":p.sha256,"effective":p.effective,"records":[n]}}
    def test_exact_source_candidate_and_absence(self):
        p,row=self.fixture()
        self.assertEqual(validate_norm_rows([row],p),1)
        with self.assertRaises(ValueError):validate_norm_rows([row],None)
        self.assertEqual(validate_norm_rows([{"source":row["source"]}],None),1)
        with self.assertRaises(ValueError):validate_norm_rows([{"source":row["source"]}],p)
    def test_wrong_quote_digest_edition_shape_status_and_reference(self):
        for mutate in (
            lambda o:o.update(nationalSourceDigest="b"*64),
            lambda o:o.update(effective="invented"),
            lambda o:o.update(status="certified"),
            lambda o:o["source"].update(edition="other"),
            lambda o:o["source"]["position"].update(path=[1,2]),
            lambda o:o["records"][0].update(quote="different"),
            lambda o:o["records"][0].update(verified=True),
            lambda o:o["records"][0].update(conditions="invented"),
            lambda o:o["records"][0].update(refs=[{"valid":False}]),
            lambda o:o.update(status="no-exact-quote"),
            lambda o:o.update(records=[])):
            p,row=self.fixture();mutate(row["normSourceCandidates"])
            with self.assertRaises(ValueError):validate_norm_rows([row],p)
    def test_actual_registered_provider_descriptor(self):
        from verification.norm_verify_generation import ROOT
        p=select_provider(ROOT,"cn_03_001","2020-05-28")
        self.assertIsNotNone(p)
        d=descriptor(p);w={"normSelection":d,"groups":[]}
        self.assertEqual(validate_workbench_norm(ROOT,w,p.law,p.edition,d),p)
        with self.assertRaises(ValueError):validate_workbench_norm(ROOT,w,p.law,p.edition,None)
        for forged in ({**d,"sha256":"b"*64},{**d,"effective":"2020-05-28"},
                       {**d,"edition":"2021-01-01"},{**d,"items":"Other.items"}):
            with self.assertRaises(ValueError):
                validate_workbench_norm(ROOT,{"normSelection":forged},p.law,p.edition,forged)
if __name__=="__main__":unittest.main()
