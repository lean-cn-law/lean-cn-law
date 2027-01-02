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
    def test_actual_identical_quotation_different_law_provider(self):
        # These independent archive locations have literally identical text AND
        # identical Norm payloads. Only exact law/edition/provision and provider
        # custody distinguish them. No native model for the second law is implied.
        from verification.norm_verify_generation import ROOT
        from verification.generate_national_corpus_shards import _rows
        from normverify_scaffold import resolve_official_articles, load_national_norms, parse_article_specs
        pairs=[]
        for law,edition,article in (("cn_01_001","2018-03-11","120"),
                                    ("cn_02_009","2001-02-28","24")):
            provider=select_provider(ROOT,law,edition)
            self.assertIsNotNone(provider)
            archive=resolve_official_articles(law,[],edition=edition,root=ROOT)
            self.assertTrue(archive.pinned and archive.registered_complete_text)
            [(paragraph,sentence,quotation)]=list(_rows(archive.articles[article]))
            [record]=load_national_norms(law,parse_article_specs([article]),root=ROOT)[article]
            self.assertEqual(record.quote,quotation)
            self.assertEqual(record.paragraph_path,str(paragraph))
            self.assertEqual(record.refs,())
            # Validator-only envelope from actual independent facts, not a native
            # source identity or a publicly approved producer artifact.
            src={"law":law,"edition":edition,"registration":"registered",
                 "articleKey":article,"quotation":quotation,"position":{"articleKey":article,"path":[paragraph,sentence]}}
            norm={"kind":record.kind,"who":record.who,"what":record.what,
                  "conditions":list(record.cond),"exceptions":list(record.exc),
                  "when":record.when,"amount":record.amt,"scope":record.scope,"quote":record.quote,"refs":[]}
            row={"source":src,"normSourceCandidates":{"source":deepcopy(src),"status":"exact-source-candidates",
                 "nationalSourceDigest":provider.sha256,"effective":provider.effective,"records":[norm]}}
            self.assertEqual(validate_norm_rows([row],provider),1)
            pairs.append((provider,row))
        (a,ra),(b,rb)=pairs
        self.assertEqual(ra["source"]["quotation"],rb["source"]["quotation"])
        self.assertEqual(ra["normSourceCandidates"]["records"],rb["normSourceCandidates"]["records"])
        self.assertNotEqual(a.sha256,b.sha256)
        for good,own,foreign,other in ((a,ra,b,rb),(b,rb,a,ra)):
            with self.assertRaises(ValueError):validate_norm_rows([own],foreign)
            forged=deepcopy(own)
            forged["normSourceCandidates"]=deepcopy(other["normSourceCandidates"])
            with self.assertRaises(ValueError):validate_norm_rows([forged],good)
            # Even if a foreign record envelope is relabelled with the local
            # coordinates, its actual foreign custody digest is rejected.
            forged["normSourceCandidates"]["source"]=deepcopy(own["source"])
            with self.assertRaises(ValueError):validate_norm_rows([forged],good)
            with self.assertRaises(ValueError):
                validate_workbench_norm(ROOT,{"normSelection":descriptor(foreign),"groups":[]},
                                        good.law,good.edition,descriptor(foreign))

if __name__=="__main__":unittest.main()
