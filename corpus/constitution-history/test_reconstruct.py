"""Local historical replay checks. Run directly with Python 3.13."""
import re
import unittest

from datetime import datetime, timedelta

from reconstruct import EDITION_DATES, edition_at, editions, source


def article(text, number):
    match = re.search(rf"^第{number}条\s*(.*?)(?=\n第[〇零一二三四五六七八九十百]+[条章节]|\Z)",
                      text, re.M | re.S)
    return match[1].strip().splitlines()


class HistoricalTexts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.texts = editions()

    def test_version_selection(self):
        previous = None
        for year, day in sorted(EDITION_DATES.items()):
            eve = datetime.strptime(str(day), "%Y%m%d") - timedelta(days=1)
            self.assertEqual(edition_at(int(eve.strftime("%Y%m%d"))), previous)
            self.assertEqual(edition_at(day), year)
            previous = year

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
