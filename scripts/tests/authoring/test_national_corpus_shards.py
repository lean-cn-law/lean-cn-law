from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import os
import tempfile
import unittest

from verification.generate_national_corpus_shards import (
    OUTPUT, discover_requirements, render_shards, check_or_write,
)
from normverify_scaffold import resolve_official_articles
from parsers import quotation_expr

ROOT = Path(os.environ.get("CNLAW_SHARD_TEST_ROOT", Path(__file__).resolve().parents[3]))


def author(module,law,edition,day,positions):
    return {
        "kind":"author","module":module,"declaration":module+".article",
        "family":module.rsplit(".",1)[0]+".editionFamily",
        "familyModule":module.rsplit(".",1)[0]+".Editions","law":law,"basis":"legal day",
        "editions":[{"reference":{"law":law,"edition":edition},"effectiveDay":day}],
        "positions":[{"edition":edition,"article":number,"paragraph":para}
                     for number,para in positions],
    }


class NationalCorpusShards(unittest.TestCase):
    def setUp(self):
        self.water = author("CnLaw.Semantics.FixedFines.WaterOutlet.Article67",
            "cn_07_007","2016-07-02",20160702,[("67","1")])
        self.civil1 = author("CnLaw.Semantics.CivilCode.Article965",
            "cn_03_001","2020-05-28",20210101,[("965","1")])
        self.civil2 = author("CnLaw.Semantics.CivilCode.Article1124",
            "cn_03_001","2020-05-28",20210101,[("1124","2")])
        self.rows = [self.water,self.civil1,self.civil2]
        self.authors = [row["module"] for row in self.rows]

    def test_actual_pinned_independent_source_full_printed_articles(self):
        req = discover_requirements(self.rows,self.authors,[])
        generated = render_shards(req,ROOT)
        self.assertEqual(set(generated),{OUTPUT/"cn_07_007.lean",OUTPUT/"cn_03_001.lean"})
        water = generated[OUTPUT/"cn_07_007.lean"].decode()
        civil = generated[OUTPUT/"cn_03_001.lean"].decode()
        # Actual independent source: the unmodeled paragraph is retained.
        water_source = resolve_official_articles("cn_07_007",[67],edition="2016-07-02",root=ROOT)
        water_paragraphs = water_source.articles["67"].paragraphs
        self.assertEqual(len(water_paragraphs),2)
        for p in water_paragraphs:
            self.assertIn(quotation_expr(p.text),water)
        self.assertIn("eabf430ffed863e95fbfed1884eaa0da012d70c82165ef087814660756b6f7df",water)
        self.assertIn("326230a203be22abd8c7f14235a117b80018bbdb9f97288c69f5c0345b9cdbe5",civil)
        self.assertIn("documents := [(.ordinary 965),(.ordinary 1124)]",civil)
        self.assertIn(quotation_expr("受遗赠人应当在知道受遗赠后六十日内，作出接受或者放弃受遗赠的表示；到期没有表示的，视为放弃受遗赠。"),civil)
        self.assertIn(quotation_expr("继承开始后，继承人放弃继承的，应当在遗产处理前，以书面形式作出放弃继承的表示；没有表示的，视为接受继承。"),civil)
        self.assertEqual(generated,render_shards(req,ROOT))

    def test_actual_published_effective_identity_mismatch_fails(self):
        wrong = dict(self.civil1,editions=[{"reference":{"law":"cn_03_001","edition":"2020-05-28"},"effectiveDay":20200528}])
        req = discover_requirements([wrong],[wrong["module"]],[])
        with self.assertRaisesRegex(ValueError,"effective date/source fingerprint disagreement"):
            render_shards(req,ROOT)

    def test_unpinned_or_incomplete_source_fails(self):
        req = discover_requirements([self.water],[self.water["module"]],[])
        def unverified(*args,**kwargs):
            source = resolve_official_articles(*args,**kwargs)
            return replace(source,pinned=False)
        with self.assertRaisesRegex(ValueError,"unverified complete"):
            render_shards(req,ROOT,resolver=unverified)

    def test_existing_provider_discovered_without_law_specific_exclusion(self):
        row = author("AuthorTree.Rule","generic_test","first",20000101,[])
        provider = {"kind":"provider","module":"Independent.Archive",
                    "references":[{"law":"generic_test","edition":"first"}]}
        self.assertEqual(discover_requirements([row,provider,provider],[row["module"]],[provider["module"]]),{})
        foreign = dict(provider,module="Other.Archive")
        with self.assertRaisesRegex(ValueError,"overlapping"):
            discover_requirements([row,provider,foreign],[row["module"]],[provider["module"],foreign["module"]])
        partial = dict(row,editions=[*row["editions"],{"reference":{"law":"generic_test","edition":"second"},"effectiveDay":20010101}])
        with self.assertRaisesRegex(ValueError,"partial"):
            discover_requirements([partial,provider],[row["module"]],[provider["module"]])
        active = dict(partial,positions=[{"edition":"first","article":"2","paragraph":"1"}])
        self.assertEqual(discover_requirements([active,provider],[row["module"]],[provider["module"]]),{})
        missing = dict(active,positions=[*active["positions"],
            {"edition":"second","article":"2","paragraph":"1"}])
        with self.assertRaisesRegex(ValueError,"misses active source"):
            discover_requirements([missing,provider],[row["module"]],[provider["module"]])
        foreign_position = dict(active,positions=[{"edition":"other","article":"2","paragraph":"1"}])
        with self.assertRaisesRegex(ValueError,"foreign edition"):
            discover_requirements([foreign_position,provider],[row["module"]],[provider["module"]])

    def test_missing_foreign_or_duplicate_compiled_owner_fails_closed(self):
        with self.assertRaisesRegex(ValueError,"incomplete"):
            discover_requirements(self.rows[:-1],self.authors,[])
        with self.assertRaisesRegex(ValueError,"duplicate"):
            discover_requirements([*self.rows,self.water],self.authors,[])
        with self.assertRaisesRegex(ValueError,"foreign"):
            discover_requirements([*self.rows,dict(self.water,module="Missing.Rule")],self.authors,[])
        wrong = dict(self.water,positions=[{"edition":"other","article":"67","paragraph":"1"}])
        with self.assertRaisesRegex(ValueError,"foreign edition"):
            discover_requirements([wrong],[wrong["module"]],[])

    def test_check_is_read_only_and_stale_unowned_output_rejected(self):
        payload = b"-- Generated by scripts/verification/generate_national_corpus_shards.py.\n"
        path = OUTPUT/"test_instrument.lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            check_or_write(root,{path:payload},True)
            check_or_write(root,{path:payload},False)
            with self.assertRaisesRegex(ValueError,"out of date"):
                check_or_write(root,{path:payload+b"changed"},False)
            self.assertEqual((root/path).read_bytes(),payload)
            with self.assertRaisesRegex(ValueError,"obsolete"):
                check_or_write(root,{},False)
            check_or_write(root,{},True)
            self.assertFalse((root/path).exists())
            (root/path).write_bytes(b"owner authored content")
            with self.assertRaisesRegex(ValueError,"unowned"):
                check_or_write(root,{path:payload},True)
            self.assertEqual((root/path).read_bytes(),b"owner authored content")


if __name__ == "__main__":
    unittest.main()
