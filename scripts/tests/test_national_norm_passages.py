"""Verbatim passage checks against the pinned text, including exact-length controls."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_norm_limits as limits
from compile_national_norms import NUMERIC_SIGNAL_RE, norm_ws
from normverify_scaffold import load_national_catalog, resolve_official_articles


# (article, paragraph) for quotations affected by the previous 220-character
# cap. The three complete quotations of exactly 220 characters are controls.
PASSAGES = {
    "cn_02_001": [(78, 1)],
    "cn_02_017": [(24, 2)],
    "cn_02_026": [(12, 1)],
    "cn_02_027": [(12, 1)],
    "cn_02_028": [(31, 1)],
    "cn_02_052": [(8, 1), (12, 1)],
    "cn_03_015": [(50, 1), (53, 1)],
    "cn_04_007": [(122, 1), (124, 1), (126, 1), (141, 1)],
    "cn_04_034": [(69, 1)],
    "cn_04_069": [(81, 1), (82, 1), (85, 1), (89, 1)],
    "cn_04_081": [(57, 2)],
    "cn_05_028": [(10, 2)],
    "cn_05_037": [(82, 1)],
    "cn_05_039": [(55, 1)],
    "cn_05_048": [(69, 1)],
    "cn_05_058": [(6, 1)],
    "cn_05_060": [(19, 1)],
    "cn_06_005": [(127, 1)],
    "cn_06_016": [(103, 3)],
    "cn_06_030": [(55, 1)],
    "cn_07_001": [(105, 1), (1095, 1), (1097, 1), (1100, 1), (1108, 1), (1152, 2), (1178, 2), (1236, 1)],
    "cn_07_007": [(32, 1)],
    "cn_07_008": [(52, 1), (52, 2), (53, 1), (53, 2)],
    "cn_07_018": [(74, 1)],
    "cn_07_023": [(15, 1)],
}


class NationalNormPassageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        index = load_national_catalog()
        grouped, _ = limits.read_rules(limits.ROOT, {m["module"]: m for m in index.values()})
        cls.rules = {
            (law, rule["article"], rule["para"]): rule
            for law in (*PASSAGES, "cn_02_002")
            for _, rank, rule in grouped[law]
            if rank == 1
        }
        with limits.numeric.CATALOG.open(encoding="utf-8") as lines:
            cls.catalog = {limits.catalog_key(json.loads(line)) for line in lines}

    def test_pinned_passages_include_their_endings(self):
        for law, positions in PASSAGES.items():
            source = resolve_official_articles(law, sorted({a for a, _ in positions}))
            self.assertTrue(source.pinned)
            for article, para in positions:
                with self.subTest(law=law, article=article, para=para):
                    rule = self.rules[law, str(article), para]
                    p = source.articles[str(article)].paragraphs[para - 1]
                    self.assertEqual(rule["quote"], p.text + "".join(p.items))

    def test_numeric_rows_stay_synchronized(self):
        linked = 0
        for law, positions in PASSAGES.items():
            for article, para in positions:
                rule = self.rules[law, str(article), para]
                signal = NUMERIC_SIGNAL_RE.search(rule["amt"] + norm_ws(rule["quote"]))
                expected = rule["kind"] == "penalty" or signal is not None
                with self.subTest(law=law, article=article, para=para):
                    self.assertEqual(limits.catalog_key(rule) in self.catalog, expected)
                linked += int(expected)
        self.assertEqual(linked, 32)

    def test_all_four_levels_of_local_elections(self):
        source = resolve_official_articles("cn_02_002", [12])
        self.assertTrue(source.pinned)
        items = source.articles["12"].paragraphs[0].items
        self.assertEqual(len(items), 4)
        rule = self.rules["cn_02_002", "12", 1]
        self.assertEqual(rule["amt"], "".join(items))
        self.assertIn("乡、民族乡、镇", rule["amt"])
        self.assertIn("每一千五百人可以增加一名代表", rule["amt"])
        self.assertTrue(limits.catalog_key(rule) in self.catalog)
