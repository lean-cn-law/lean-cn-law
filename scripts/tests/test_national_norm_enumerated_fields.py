"""Check long enumerations against the pinned source, including the numeric export."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_norm_limits as limits
from compile_national_norms import NUMERIC_SIGNAL_RE, norm_ws, screen_tensions
from normverify_scaffold import load_national_catalog, resolve_official_articles


# Law, article, paragraph, rule rank, field, one-based list element (0 for a
# scalar), whether to keep the item numbers, and the original lead-in.
# The list itself must come from the pinned provision, never a copied fixture.
ENUMERATIONS = [
    ("cn_02_001", 35, 1, 1, "what", 0, True, "在本级人民代表大会及其常务委员会领导下，开展下列工作："),
    ("cn_02_001", 73, 1, 1, "what", 0, False, "行使下列职权："),
    ("cn_02_001", 76, 1, 1, "what", 0, False, "行使下列职权："),
    ("cn_02_018", 6, 1, 1, "who", 0, False, ""),
    ("cn_02_021", 6, 1, 1, "who", 0, False, ""),
    ("cn_02_031", 15, 1, 1, "what", 0, True, "领导全国武装力量，行使下列职权："),
    ("cn_02_033", 28, 1, 1, "scope", 0, True, ""),
    ("cn_02_033", 35, 2, 1, "scope", 0, True, ""),
    ("cn_02_047", 43, 1, 1, "what", 0, True, "可以采取香港特别行政区现行法律准予警方等执法部门在调查严重犯罪案件时采取的各种措施，并可以采取以下措施："),
    ("cn_03_002", 10, 1, 1, "what", 0, False, "不得将下列标志作为商标使用："),
    ("cn_03_010", 131, 1, 1, "what", 0, True, "不得有下列行为："),
    ("cn_03_010", 154, 1, 1, "what", 0, True, "采取下列措施："),
    ("cn_03_013", 51, 1, 1, "what", 0, True, "包括："),
    ("cn_03_013", 80, 2, 1, "what", 0, True, "前款所称重大事件包括："),
    ("cn_03_013", 81, 2, 1, "what", 0, True, "前款所称重大事件包括："),
    ("cn_03_018", 113, 1, 1, "what", 0, False, "依法履行职责，有权采取下列措施："),
    ("cn_03_023", 12, 2, 1, "what", 0, True, "禁止以下列手段操纵期货市场，影响或者意图影响期货交易价格或者期货交易量："),
    ("cn_03_023", 104, 1, 1, "what", 0, True, "履行下列职责："),
    ("cn_03_023", 105, 2, 1, "what", 0, True, "依法履行下列职责："),
    ("cn_03_023", 106, 1, 1, "what", 0, True, "依法履行职责，有权采取下列措施："),
    ("cn_04_005", 100, 1, 1, "cond", 1, False, "有下列情形之一："),
    ("cn_04_007", 127, 1, 1, "cond", 1, True, "违反本法规定，有下列行为之一："),
    ("cn_04_007", 137, 1, 1, "cond", 1, False, "有下列行为之一："),
    ("cn_04_011", 48, 1, 1, "scope", 0, False, ""),
    ("cn_04_019", 90, 1, 1, "cond", 1, False, "从事"),
    ("cn_04_028", 12, 1, 1, "cond", 1, True, "对下列科技成果转化项目："),
    ("cn_04_036", 30, 1, 1, "scope", 0, False, ""),
    ("cn_04_043", 12, 1, 1, "scope", 0, False, ""),
    ("cn_04_046", 63, 1, 1, "cond", 1, False, "有下列行为之一："),
    ("cn_04_046", 72, 1, 1, "cond", 1, False, "有下列行为之一："),
    ("cn_04_047", 31, 1, 1, "cond", 1, False, "有下列情形之一的："),
    ("cn_04_052", 33, 1, 1, "what", 0, False, "符合食品安全标准，并符合下列要求："),
    ("cn_04_052", 34, 1, 1, "what", 0, False, "生产经营下列食品、食品添加剂、食品相关产品："),
    ("cn_04_053", 15, 1, 1, "scope", 0, False, ""),
    ("cn_04_053", 19, 1, 1, "scope", 0, False, ""),
    ("cn_04_080", 75, 1, 1, "cond", 1, False, "有列举情形之一："),
    ("cn_04_080", 79, 1, 1, "cond", 1, False, "有列举情形之一："),
    ("cn_04_081", 36, 1, 1, "what", 0, True, "根据可能发生的突发公共卫生事件的性质、可能造成的危害，采取下列一项或者多项措施："),
    ("cn_05_002", 4, 1, 1, "cond", 1, False, "取得"),
    ("cn_05_027", 98, 1, 1, "cond", 1, True, "违反本法规定，有下列行为之一："),
    ("cn_05_031", 90, 1, 1, "what", 0, True, "本法下列用语的含义是："),
    ("cn_05_039", 52, 1, 1, "cond", 1, False, "有列举情形之一："),
    ("cn_05_039", 54, 1, 1, "cond", 1, False, "有列举行为之一："),
    ("cn_05_063", 12, 1, 1, "cond", 1, False, "凭证属于下列范围："),
    ("cn_05_066", 37, 1, 4, "cond", 1, False, "属于下列货物、物品："),
    ("cn_05_067", 22, 1, 1, "scope", 0, True, ""),
    ("cn_05_067", 24, 1, 1, "scope", 0, True, ""),
    ("cn_06_008", 33, 1, 1, "scope", 0, False, ""),
    ("cn_06_015", 69, 1, 1, "cond", 1, False, "违反本法规定，有下列行为之一："),
    ("cn_06_015", 70, 1, 1, "cond", 1, False, "有下列行为之一："),
    ("cn_06_015", 71, 1, 1, "cond", 1, False, "违反本法规定，有下列行为之一："),
    ("cn_06_015", 72, 1, 1, "cond", 1, False, "违反本法规定，有下列行为之一："),
    ("cn_07_001", 176, 1, 1, "scope", 0, False, ""),
    ("cn_07_001", 1062, 1, 1, "cond", 1, False, "有下列情形之一："),
    ("cn_07_001", 1136, 1, 1, "cond", 2, False, "有下列情形之一："),
    ("cn_07_001", 1162, 1, 1, "cond", 1, True, "违反本法规定，有下列情形之一："),
    ("cn_07_001", 1166, 1, 1, "cond", 1, True, "违反本法规定，有下列情形之一："),
    ("cn_07_001", 1201, 1, 1, "cond", 1, False, "违反本法规定，有下列情形之一："),
    ("cn_08_002", 4, 1, 1, "what", 0, True, "本法所称间谍行为，是指下列行为："),
    ("cn_09_005", 6, 2, 1, "what", 0, True, "下列海事诉讼的地域管辖，依照以下规定："),
]


class NationalNormEnumerationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = load_national_catalog()
        grouped, _ = limits.read_rules(limits.ROOT, {m["module"]: m for m in cls.index.values()})
        laws = {row[0] for row in ENUMERATIONS} | {"cn_02_014", "cn_07_023"}
        cls.rules = {
            (law, int(rule["article"]), rule["para"], rank): rule
            for law in laws
            for _, rank, rule in grouped[law]
            if rule["article"].isdigit()
        }
        cls.food_rules = [rule for _, _, rule in grouped["cn_04_052"]]
        with limits.numeric.CATALOG.open(encoding="utf-8") as lines:
            cls.catalog = {limits.catalog_key(json.loads(line)) for line in lines}

    def test_entire_enumerations_retaining_the_original_style(self):
        for law, article, para, rank, field, index, numbered, header in ENUMERATIONS:
            with self.subTest(law=law, article=article, para=para, rank=rank, field=field):
                source = resolve_official_articles(law, [article])
                self.assertTrue(source.pinned)
                items = source.articles[str(article)].paragraphs[para - 1].items
                self.assertGreaterEqual(len(items), 4)
                for item in items:
                    self.assertRegex(item, r"^（[一二三四五六七八九十]+）")
                if not numbered:
                    items = [item.split("）", 1)[1] for item in items]
                expected = header + "".join(items).removesuffix("。")
                actual = self.rules[law, article, para, rank][field]
                self.assertEqual(actual[index - 1] if index else actual, expected)

    def test_dependent_numeric_records(self):
        linked = 0
        for law, article, para, rank, *_ in ENUMERATIONS:
            rule = self.rules[law, article, para, rank]
            signal = NUMERIC_SIGNAL_RE.search(rule["amt"] + norm_ws(rule["quote"]))
            expected = rule["kind"] == "penalty" or signal is not None
            linked += int(expected)
            with self.subTest(law=law, article=article, para=para, rank=rank):
                self.assertEqual(limits.catalog_key(rule) in self.catalog, expected)
        self.assertEqual(linked, 24)

    def test_food_safety_pair_is_regenerated_with_the_rule(self):
        law = "cn_04_052"
        expected = screen_tensions({law: self.food_rules}, self.index)
        path = limits.ROOT / "results/national_300_norms/norm_tension_candidates.jsonl"
        with path.open(encoding="utf-8") as lines:
            actual = [r for r in map(json.loads, lines) if r["law_id"] == law]
        def relevant(rows):
            return [r for r in rows if r["norm_a"]["article"] == "33"
                    and r["norm_b"]["article"] == "38"]
        self.assertEqual(len(relevant(expected)), 1)
        self.assertEqual(relevant(actual), relevant(expected))

    def test_complete_fields_that_happen_to_hit_the_old_limit(self):
        # The publication method following the list lies outside the scope.
        scope = self.rules["cn_02_014", 61, 1, 1]["scope"]
        text = resolve_official_articles("cn_02_014", [61]).articles["61"].paragraphs[0].text
        self.assertEqual(scope, text.split("选举产生的", 1)[1].split("，以全国人民代表大会", 1)[0])
        # Only the closing punctuation was omitted in this condition.
        items = resolve_official_articles("cn_07_023", [54]).articles["54"].paragraphs[0].items
        body = "".join(item.split("）", 1)[1] for item in items)
        self.assertEqual(self.rules["cn_07_023", 54, 1, 1]["cond"][0],
                         "在青藏高原有下列行为之一：" + body.removesuffix("。"))
