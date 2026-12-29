"""Check statutory enumerations re-extracted from pinned text after a legacy cut-off."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_norm_limits as limits
from compile_national_norms import NUMERIC_SIGNAL_RE, norm_ws
from normverify_scaffold import load_national_catalog, resolve_official_articles


# Law, article, paragraph, field, one-based list element (0 for a scalar),
# statutory item count and normalized field introduction.
SCALARS = [
    ("cn_02_001", 11, 1, "what", 0, 15, "行使下列职权："),
    ("cn_02_001", 12, 1, "what", 0, 14, "行使下列职权："),
    ("cn_02_001", 50, 1, "what", 0, 18, "行使下列职权："),
    ("cn_02_047", 29, 1, "cond", 1, 5, None),
    ("cn_03_004", 52, 1, "cond", 1, 11, "有下列侵权行为之一："),
    ("cn_03_004", 53, 1, "cond", 1, 8, "有下列侵权行为之一："),
    ("cn_03_005", 52, 1, "cond", 1, 12, "在责任期间货物发生的灭失、损坏，或者迟延交付是由于下列原因之一造成的："),
    ("cn_03_005", 217, 1, "scope", 0, 6, ""),
    ("cn_03_018", 52, 1, "what", 0, 17, "应当包括下列内容："),
    ("cn_03_023", 84, 2, "cond", 1, 2, "有《中华人民共和国公司法》规定的不适合担任公司董事、监事、高级管理人员的情形或者下列情形之一："),
    ("cn_04_005", 103, 1, "cond", 1, 13, "船舶在海上航行、停泊、作业，有下列情形之一："),
    ("cn_04_021", 38, 1, "scope", 0, 7, "下列房地产："),
    ("cn_04_021", 45, 1, "scope", 0, 4, "条件包括："),
    ("cn_04_043", 72, 1, "cond", 1, 8, "行政机关及其工作人员违反本法的规定，有下列情形之一："),
    ("cn_04_046", 43, 1, "cond", 1, 5, "有下列行为之一："),
    ("cn_05_039", 64, 1, "who", 0, 4, "在境内设立的下列机构："),
    ("cn_06_022", 83, 1, "cond", 1, 6, "违反本法规定，有列举行为之一："),
    ("cn_06_022", 93, 1, "cond", 2, 8, "有列举行为之一："),
    ("cn_06_022", 94, 1, "cond", 2, 13, "有列举行为之一："),
    ("cn_06_024", 110, 1, "cond", 1, 9, "慈善组织有下列情形之一："),
    ("cn_07_001", 1165, 1, "cond", 1, 6, "违反本法规定，土壤污染责任人或者土地使用权人有下列情形之一："),
    ("cn_09_002", 12, 1, "scope", 0, 12, ""),
]


class ReextractedEnumerationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        meta = load_national_catalog()
        grouped, _ = limits.read_rules(limits.ROOT, {m["module"]: m for m in meta.values()})
        laws = {v[0] for v in SCALARS} | {"cn_02_046", "cn_04_048", "cn_05_020", "cn_07_001"}
        cls.rules = {
            (law, int(row["article"]), row["para"]): row
            for law in laws
            for _, rank, row in grouped[law]
            if rank == 1 and row["article"].isdigit()
        }
        with limits.numeric.CATALOG.open(encoding="utf-8") as lines:
            cls.catalog = {limits.catalog_key(json.loads(line)) for line in lines}

    def provision(self, law, article, para, count):
        source = resolve_official_articles(law, [article])
        self.assertTrue(source.pinned)
        provision = source.articles[str(article)].paragraphs[para - 1]
        self.assertEqual(len(provision.items), count)
        return provision

    def test_all_items_in_order_including_qualifications(self):
        for law, article, para, field, index, count, head in SCALARS:
            with self.subTest(law=law, article=article):
                provision = self.provision(law, article, para, count)
                items = provision.items
                if law == "cn_02_047":
                    head = provision.text.split("，均属犯罪", 1)[0] + "："
                if law not in {"cn_02_047", "cn_07_001"}:
                    items = [item.split("）", 1)[1] for item in items]
                expected = head + "".join(items).removesuffix("。")
                actual = self.rules[law, article, para][field]
                self.assertEqual(actual[index - 1] if index else actual, expected)

    def test_lists_with_a_shared_condition_or_subject(self):
        for law, article, count in [
            ("cn_02_046", 63, 11), ("cn_04_048", 13, 7),
            ("cn_05_020", 29, 7), ("cn_07_001", 1120, 8),
        ]:
            with self.subTest(law=law, article=article):
                items = self.provision(law, article, 1, count).items
                expected = [s.split("）", 1)[1].rstrip("；。").removesuffix("的") for s in items]
                if law == "cn_04_048":
                    # The court and the competent department are independent subjects.
                    expected = ["申请人" + s if j in (1, 2, 3, 4, 6) else s
                                for j, s in enumerate(expected, 1)]
                if law == "cn_07_001":
                    expected.insert(0, "违反本法规定")
                self.assertEqual(self.rules[law, article, 1]["cond"], expected)

    def test_catalog_still_matches_each_rule(self):
        targets = [(law, article, para) for law, article, para, *_ in SCALARS]
        targets += [("cn_02_046", 63, 1), ("cn_04_048", 13, 1),
                    ("cn_05_020", 29, 1), ("cn_07_001", 1120, 1)]
        linked = 0
        for key in targets:
            rule = self.rules[key]
            expected = rule["kind"] == "penalty" or bool(
                NUMERIC_SIGNAL_RE.search(rule["amt"] + norm_ws(rule["quote"])))
            with self.subTest(key=key):
                self.assertEqual(limits.catalog_key(rule) in self.catalog, expected)
            linked += int(expected)
        self.assertEqual(linked, 14)
