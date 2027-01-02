"""Local historical replay checks. Run directly with Python 3.13."""
import re
import unittest

from datetime import datetime, timedelta

from reconstruct import EDITION_DATES, article_evidence, article_location, article_number, article_paragraphs, edition_at, editions, numbered_articles, source


def article(text, number):
    match = re.search(rf"^第{number}条\s*(.*?)(?=\n第[〇零一二三四五六七八九十百]+[条章节]|\Z)",
                      text, re.M | re.S)
    return match[1].strip().splitlines()


class HistoricalTexts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.texts = editions()

    def test_author_preflight_same_address_only(self):
        self.assertEqual([article_number(n) for n in [1, 11, 101, 110, 111, 143]],
                         ["一", "十一", "一百零一", "一百一十", "一百一十一", "一百四十三"])
        result = article_evidence(4)
        self.assertTrue(result["addressOnly"])
        rows = result["editions"]
        self.assertEqual([len(r["paragraphs"]) for r in rows], [4] * 6)
        self.assertTrue(all(r["paragraphs"] == rows[0]["paragraphs"] for r in rows[:5]))
        self.assertEqual(rows[-1]["paragraphs"],
                         [rows[0]["paragraphs"][0].replace("平等、团结、互助关系", "平等团结互助和谐关系"),
                          *rows[0]["paragraphs"][1:]])
        self.assertEqual([r["kind"] for r in rows], ["fixed", "reconstructed", "reconstructed",
                                                     "reconstructed", "fixed", "fixed"])
        self.assertEqual([item["edition"] for item in rows[3]["sources"]],
                         ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15"])
        end = article_evidence(143)["editions"]
        self.assertTrue(all(r["paragraphs"] is None for r in end[:5]))
        self.assertEqual(end[-1]["paragraphs"], ["中华人民共和国首都是北京。"])

    def test_numbered_archive_rejects_missing_duplicate_or_reordered_headings(self):
        for text in (
            "第一条　甲。\n第三条　丙。",
            "第一条　甲。\n第二条　乙。\n第二条　乙。",
            "第二条　乙。\n第一条　甲。",
        ):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "unexpected heading"):
                numbered_articles(text)

    def test_archive_addresses_do_not_treat_printed_items_as_paragraphs(self):
        from archive_addresses import addressable_editions

        from unittest.mock import patch

        unknown = {"editions": [{"edition": "2018-03-11",
                                "paragraphs": ["引导句：", "（一）测试项。"]}]}
        with patch("archive_addresses.article_evidence", return_value=unknown):
            with self.assertRaisesRegex(ValueError, "article 90 has printed items"):
                addressable_editions(90)
        for row in addressable_editions(30):
            self.assertEqual(len(row["paragraphs"]), 3)
            self.assertEqual(row["paragraphs"][0],
                             "中华人民共和国的行政区域划分如下：（一）全国分为省、自治区、直辖市；"
                             "（二）省、自治区分为自治州、县、自治县、市；（三）县、自治县分为乡、民族乡、镇。")
        for row in addressable_editions(31):
            self.assertTrue(row["paragraphs"][0].startswith("国家在必要时得设立特别行政区。"))

    def test_congress_powers_are_addressed_as_printed_items(self):
        from archive_addresses import _numbered_segments, sentence_source_evidence

        editions = {row["edition"]: row for row in sentence_source_evidence(62)}
        current = editions["2018-03-11"]
        self.assertEqual([p["address"] for p in current["paragraphs"]], ["1"])
        self.assertEqual(current["numbered_groups"][0]["items"][6], "（七）选举国家监察委员会主任；")
        for row in article_evidence(62)["editions"]:
            key, lines = row["edition"], row["paragraphs"]
            with self.subTest(edition=key):
                introduction, items = _numbered_segments(lines, key, 62)
                self.assertEqual(lines, [introduction, *items])
                self.assertEqual([i for i, item in enumerate(items, 1) if item.count("；") > 1], [5, 6])
                first, rest = items[4].split("；", 1)
                broken = [introduction, *items[:4], first + "；", rest, *items[5:]]
                with self.assertRaisesRegex(ValueError, "item coverage"):
                    _numbered_segments(broken, key, 62)
                wrong_number = [introduction, *items[:6], "（八）" + items[6][len("（七）"):], *items[7:]]
                with self.assertRaisesRegex(ValueError, "malformed printed item 7"):
                    _numbered_segments(wrong_number, key, 62)
                combined = [introduction, *items[:4], items[4] + items[5], *items[5:]]
                with self.assertRaisesRegex(ValueError, "combined printed item 5"):
                    _numbered_segments(combined, key, 62)

    def test_standing_committee_powers_keep_versioned_item_addresses(self):
        from archive_addresses import _numbered_segments, sentence_source_evidence

        editions = {row["edition"]: row for row in sentence_source_evidence(67)}
        self.assertEqual(sum(len(row["numbered_groups"][0]["items"])
                             for row in editions.values()), 127)
        for row in article_evidence(67)["editions"]:
            key, lines = row["edition"], row["paragraphs"]
            with self.subTest(edition=key):
                printed = editions[key]
                self.assertEqual(printed["paragraphs"],
                                 [{"address": "1", "sentences": ["".join(lines)]}])
                self.assertEqual(printed["numbered_groups"],
                                 [{"paragraph": "1", "sentence": 1, "items": lines[1:]}])
                latest = key == "2018-03-11"
                self.assertEqual(len(lines[1:]), 22 if latest else 21)
                self.assertTrue(lines[11].startswith(
                    "（十一）根据国家监察委员会主任的提请" if latest
                    else "（十一）根据最高人民法院院长的提请"))
                approval = lines[13 if latest else 12]
                self.assertIn("，并且批准", approval)
                broken = [*lines[:-1], lines[-2][:lines[-2].index("）") + 1] +
                          lines[-1][lines[-1].index("）") + 1:]]
                with self.assertRaisesRegex(ValueError, "malformed printed item"):
                    _numbered_segments(broken, key, 67)

    def test_council_powers_keep_eighteen_items_and_versioned_text(self):
        from archive_addresses import _numbered_segments, sentence_source_evidence

        rows = list(sentence_source_evidence(89))
        self.assertEqual(len(rows), 6)
        for row in rows:
            edition = row["edition"]
            with self.subTest(edition=edition):
                group, = row["numbered_groups"]
                items = group["items"]
                self.assertEqual((group["paragraph"], group["sentence"], len(items)), ("1", 1, 18))
                self.assertEqual("生态文明建设" in items[5], edition == "2018-03-11")
                self.assertEqual("和监察" in items[7], edition != "2018-03-11")
                self.assertEqual("紧急状态" in items[15], edition >= "2004-03-14")
                self.assertIn("指示", items[12])
                self.assertNotIn("指示", items[13])
                broken = ["国务院行使下列职权：", *items]
                broken[13] = broken[13].replace("（十三）", "（十四）", 1)
                with self.assertRaisesRegex(ValueError, "malformed printed item 13"):
                    _numbered_segments(broken, edition, 89)

    def test_council_composition_printing_maps_to_three_legal_paragraphs(self):
        from archive_addresses import _composition_paragraphs, sentence_source_evidence

        evidence = {row["edition"]: row for row in sentence_source_evidence(86)}
        for raw in article_evidence(86)["editions"]:
            edition, lines = raw["edition"], raw["paragraphs"]
            with self.subTest(edition=edition):
                self.assertEqual(len(lines), 10)
                self.assertEqual(evidence[edition]["numbered_groups"], [])
                self.assertEqual(evidence[edition]["paragraphs"], [
                    {"address": "1", "sentences": ["".join(lines[:8])]},
                    {"address": "2", "sentences": [
                        "国务院实行总理负责制。", "各部、各委员会实行部长、主任负责制。"]},
                    {"address": "3", "sentences": [lines[9]]},
                ])
                broken = [*lines[:2], lines[2][:-1] + "。", *lines[3:]]
                with self.assertRaisesRegex(ValueError, "article 86 malformed composition list"):
                    _composition_paragraphs(broken, edition, 86)
                with self.assertRaisesRegex(ValueError, "article 86 malformed composition list"):
                    _composition_paragraphs(lines[:3] + lines[4:], edition, 86)

    def test_committee_composition_printing_maps_to_four_legal_paragraphs(self):
        from archive_addresses import addressable_editions

        original = {row["edition"]: row["paragraphs"] for row in article_evidence(65)["editions"]}
        for row in addressable_editions(65):
            lines = original[row["edition"]]
            with self.subTest(edition=row["edition"]):
                self.assertEqual(len(lines), 8)
                self.assertEqual(row["paragraphs"], ["".join(lines[:5]), *lines[5:]])
                self.assertNotIn("printed_items", row)

    def test_every_current_numbered_article_ends_before_the_next_heading(self):
        text = source("edition", 2018)
        for n in range(1, 144):
            with self.subTest(article=n):
                rows = article_paragraphs(text, n)
                self.assertTrue(rows)
                self.assertFalse(any(re.match(r"^第[一二三四五六七八九十百〇零]+[条章节]", p)
                                     for p in rows))
        self.assertIsNone(article_paragraphs(text, 144))

    def test_author_chapter_and_section_follow_each_edition(self):
        current = source("edition", 2018)
        for n, chapter, section in [
            (3, "第一章　总纲", None),
            (32, "第一章　总纲", None),
            (33, "第二章　公民的基本权利和义务", None),
            (56, "第二章　公民的基本权利和义务", None),
            (57, "第三章　国家机构", "第一节　全国人民代表大会"),
            (124, "第三章　国家机构", "第七节　监察委员会"),
            (129, "第三章　国家机构", "第八节　人民法院和人民检察院"),
            (143, "第四章　国旗、国歌、国徽、首都", None),
        ]:
            with self.subTest(article=n):
                self.assertEqual(article_location(current, n), {"chapter": chapter, "section": section})
        for end, start, chapter in [
            (32, 1, "第一章　总纲"),
            (56, 33, "第二章　公民的基本权利和义务"),
            (140, 57, "第三章　国家机构"),
            (143, 141, "第四章　国旗、国歌、国徽、首都"),
        ]:
            self.assertEqual({article_location(current, n)["chapter"] for n in range(start, end + 1)},
                             {chapter})
        rows = article_evidence(124, (2004, 2018))["editions"]
        self.assertIn("人民法院", rows[0]["location"]["section"])
        self.assertEqual(rows[1]["location"]["section"], "第七节　监察委员会")
        self.assertIsNone(article_location(current, 144))

    def test_version_selection(self):
        previous = None
        for year, day in sorted(EDITION_DATES.items()):
            eve = datetime.strptime(str(day), "%Y%m%d") - timedelta(days=1)
            self.assertEqual(edition_at(int(eve.strftime("%Y%m%d"))), previous)
            self.assertEqual(edition_at(day), year)
            previous = year

    def test_article_one_editions_and_insertion(self):
        def rows(year):
            return article(self.texts[year] if year in self.texts else source("edition", year), "一")

        article_1954 = ["中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主国家。"]
        article_1975 = ["中华人民共和国是工人阶级领导的以工农联盟为基础的无产阶级专政的社会主义国家。"]
        retained = [
            "中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。",
            "社会主义制度是中华人民共和国的根本制度。禁止任何组织或者个人破坏社会主义制度。",
        ]
        added = "中国共产党领导是中国特色社会主义最本质的特征。"
        self.assertEqual(rows(1954), article_1954)
        for year in (1975, 1978, 1979, 1980):
            with self.subTest(year=year):
                self.assertEqual(rows(year), article_1975)
        for year in (1982, 1988, 1993, 1999, 2004):
            with self.subTest(year=year):
                self.assertEqual(rows(year), retained)
        self.assertEqual(rows(2018), [retained[0], retained[1].replace("。", "。" + added, 1)])
        self.assertIn("第三十六条　宪法第一条第二款", source("amendment", 2018))
        self.assertIn(added, source("amendment", 2018))

    def test_1979_paragraph_movements(self):
        before = article(source("edition", 1978), "三十五")
        after = article(self.texts[1979], "三十五")
        self.assertEqual(after[:1] + after[2:3] + after[5:], [before[0], before[2], before[4]])
        self.assertIn("县和县以上的地方各级人民代表大会设立常务委员会", after[3])
        self.assertIn("常务委员会召集", after[4])
        self.assertIn("革命委员会召集", before[3])
        # The next official resolution quotes the entire predecessor Article 45.
        self.assertIn(article(self.texts[1979], "四十五")[0], source("amendment", 1980))
        self.assertEqual(article(self.texts[1980], "三十五"), after)
        self.assertEqual(article(self.texts[1980], "四十五"),
                         ["公民有言论、通信、出版、集会、结社、游行、示威、罢工的自由。"])

    def test_1999_against_independent_2004_consolidation(self):
        old, later = self.texts[1999], source("edition", 2004)
        headings = r"^第([〇零一二三四五六七八九十百]+)条"
        numbers = re.findall(headings, old, re.M)
        self.assertEqual(numbers, re.findall(headings, later, re.M))
        def body(text, number):
            return re.sub(r"\s+", "", "".join(article(text, number)))
        changes = [n for n in numbers if body(old, n) != body(later, n)]
        # The 2004 amendment, items 20–31. Preamble and chapter headings are separate.
        self.assertEqual(changes, "十 十一 十三 十四 三十三 五十九 六十七 八十 八十一 八十九 九十八 一百三十六".split())
        amendment = source("amendment", 2004)
        for text in (old, later):
            self.assertIn(article(text, "五十九")[0], amendment)

    def test_council_first_twelve_items_across_six_editions(self):
        base = article(source("edition", 1982), "八十九")[1:13]
        self.assertEqual(len(base), 12)
        for year in (1988, 1993, 1999):
            self.assertEqual(article(self.texts[year], "八十九")[1:13], base)
        self.assertEqual(article(source("edition", 2004), "八十九")[1:13], base)
        current = article(source("edition", 2018), "八十九")[1:13]
        self.assertEqual([i for i, (a,b) in enumerate(zip(base,current,strict=True), 1) if a != b], [6,8])

    def test_later_independent_sources(self):
        consolidated = source("edition", 2004)
        self.assertEqual(article(self.texts[1988], "十")[3], article(consolidated, "十")[3])
        for number in ("七", "十五", "十六", "十七"):
            self.assertEqual(article(self.texts[1993], number), article(consolidated, number))
        self.assertIn(article(self.texts[1993], "九十八")[0], source("amendment", 2004))
        for number in ("五", "六", "八", "二十八", "五十七", "五十八"):
            self.assertEqual(article(self.texts[1999], number), article(consolidated, number))
        self.assertEqual(article(self.texts[1999], "五")[1:], article(self.texts[1993], "五"))


if __name__ == "__main__":
    unittest.main()
