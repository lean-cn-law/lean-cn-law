"""Current national rules whose lists previously stopped after six items."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_norm_limits as limits
from normverify_scaffold import load_national_catalog, resolve_official_articles


# law, article, paragraph, list, expected number of printed items
LISTS = (
    ("cn_03_012", 85, 1, "cond", 7),
    ("cn_04_004", 22, 1, "cond", 10),
    ("cn_04_036", 11, 1, "cond", 15),
    ("cn_04_036", 39, 1, "cond", 10),
    ("cn_04_044", 99, 1, "cond", 8),
    ("cn_04_055", 58, 1, "exc", 7),
    ("cn_05_002", 10, 1, "cond", 7),
    ("cn_05_047", 47, 1, "cond", 9),
    ("cn_06_005", 92, 1, "cond", 7),
    ("cn_07_018", 2, 2, "cond", 8),
    ("cn_09_006", 8, 1, "cond", 8),
)


class NationalNormListTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        index = load_national_catalog()
        grouped, _ = limits.read_rules(limits.ROOT, {m["module"]: m for m in index.values()})
        cls.rules = {
            (law, int(rule["article"]), rule["para"]): rule
            for law, article, para, _, _ in LISTS
            for _, rank, rule in grouped[law]
            if (rule["article"], rule["para"], rank) == (str(article), para, 1)
        }

    def test_every_printed_item_is_retained_in_order(self):
        for law, article, para, field, count in LISTS:
            with self.subTest(law=law, article=article):
                rule = self.rules[law, article, para]
                source = resolve_official_articles(law, [article])
                self.assertTrue(source.pinned)
                items = source.articles[str(article)].paragraphs[para - 1].items
                self.assertEqual(len(items), count)
                self.assertEqual(
                    limits.compare_list(rule[field], items),
                    {"status": "complete", "remaining_items": []},
                )

    def test_exceptions_remain_exceptions(self):
        mobilization = self.rules["cn_04_055", 58, 1]
        self.assertEqual(mobilization["cond"], [])
        self.assertIn("免予担负国防勤务", mobilization["exc"][-1])
        extradition = self.rules["cn_09_006", 8, 1]
        exception, = extradition["exc"]
        self.assertIn("重新审判机会", exception)
        self.assertTrue(extradition["cond"][-1].endswith(exception))

    def test_linked_numeric_rows_keep_the_same_lists(self):
        with limits.numeric.CATALOG.open(encoding="utf-8") as lines:
            rows = [json.loads(line) for line in lines]
        for law, article in (("cn_04_044", 99), ("cn_04_055", 58), ("cn_05_047", 47)):
            with self.subTest(law=law):
                rule = self.rules[law, article, 1]
                row, = [
                    r for r in rows
                    if (r["law_id"], r["article"], r["para"]) == (law, str(article), 1)
                ]
                self.assertEqual(limits.catalog_key(row), limits.catalog_key(rule))
