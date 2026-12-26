import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parents[2]))

from earlier_term_occurrences import address, search, search_many


class EarlierTerms(unittest.TestCase):
    law, edition = "fixture_statute", "2020-07-02"

    def fixture_archive(self, law, edition):
        if law != self.law:
            raise ValueError("no unique archive")
        positions = {"2000-01-01": ("7", "9"), self.edition: ("10", "12")}
        if edition not in positions:
            raise ValueError("specify an exact registered edition")
        flag_article, final = positions[edition]
        return [
            ("2", "1", "服务有记录。"), ("2", "2", "应由地方各级提供服务。"),
            ("3", "2", "地方各级共同登记。"), ("3", "4", "由管理单位统一领导。"),
            (flag_article, "1", "服务标志应保持可见。"), (final, "1", "规则至此。"),
        ]

    def setUp(self):
        reader = patch("earlier_term_occurrences.archive", side_effect=self.fixture_archive)
        reader.start()
        self.addCleanup(reader.stop)


    def test_archived_text_without_exports(self):
        result = search("地方各级", self.law, self.edition, "3")
        self.assertEqual(result["matchCount"], 1)
        row, = result["matches"]
        self.assertEqual((row["article"], row["paragraph"]), ("2", "2"))
        self.assertEqual(row["quotation"][row["start"]:row["end"]], "地方各级")
        self.assertEqual((row["nodes"], row["exportStatus"]), ([], "unknown"))
        self.assertEqual(search("地方各级", self.law, self.edition, "2")["matches"], [])
        self.assertEqual(search("地方各级", self.law, "2000-01-01", "3")["matchCount"], 1)

    def test_compiled_node_and_exact_export(self):
        row, = search("地方各级", self.law, self.edition, "3")["matches"]
        text = row["quotation"]
        quote = dict(registration="registered", law=self.law, edition=self.edition,
                     article="2", paragraph="2", quotation=text, key="localServices", nodes=[
                         dict(parent=None, word=None, syntaxCategory="S"),
                         dict(parent=0, word=text[:row["start"]], syntaxCategory="NOUN"),
                         dict(parent=0, word=None, syntaxCategory="NOUN"),
                         dict(parent=2, word="地方", syntaxCategory="NOUN"),
                         dict(parent=2, word="各级", syntaxCategory="NOUN"),
                         dict(parent=0, word=text[row["end"]:], syntaxCategory="NOUN"),
                     ])
        entry = dict(id="localServices.localLevelsTerm", term="地方各级",
                     source=f"{self.law}:{self.edition}:2:2", quotation=text,
                     firstToken=1, tokenCount=2)
        other = {**entry, "source": f"{self.law}:2000-01-01:2:2", "id": "wrong"}
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote], exports=[entry, other])
        match, = result["matches"]
        node, = match["nodes"]
        self.assertEqual((node["ordinal"], node["exports"], match["exportStatus"]),
                         (2, [entry["id"]], "exported"))
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote], exports=[other])
        self.assertEqual(result["matches"][0]["exportStatus"], "not-in-verified-index")
        retained = {**other, "id": "retained", "recordedWindows": [{
            "edition": self.edition, "window": {"from": 20200702, "until": None},
        }]}
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote], exports=[retained])
        self.assertEqual(result["matches"][0]["nodes"][0]["exports"], ["retained"])
        moved = {**retained, "source": f"{self.law}:2000-01-01:1:1",
                 "printedSources": [f"{self.law}:2000-01-01:1:1", entry["source"]]}
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote], exports=[moved])
        self.assertEqual(result["matches"][0]["nodes"][0]["exports"], ["retained"])
        variant = {**retained, "firstToken": 0, "quotation": "旧文", "printedDefinitions": [entry]}
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote], exports=[variant])
        self.assertEqual(result["matches"][0]["nodes"][0]["exports"], ["retained"])
        for bad in ([], [entry, entry], [other], [{**entry, "firstToken": 0}]):
            result = search("地方各级", self.law, self.edition, "3", syntax=[quote],
                            exports=[{**retained, "printedDefinitions": bad}])
            self.assertEqual(result["matches"][0]["exportStatus"], "not-in-verified-index")
        for bad in ([], [entry["source"]] * 2, [f"{self.law}:{self.edition}:2:1"]):
            result = search("地方各级", self.law, self.edition, "3", syntax=[quote],
                            exports=[{**retained, "printedSources": bad, "occurrences": [entry]}])
            self.assertEqual(result["matches"][0]["exportStatus"], "not-in-verified-index")
        result = search("地方各级", self.law, self.edition, "3", syntax=[quote],
                        exports=[{**retained, "quotation": "异文"}])
        self.assertEqual(result["matches"][0]["exportStatus"], "not-in-verified-index")
        result = search("地方各级", self.law, self.edition, "3",
                        syntax=[{**quote, "law": "wrong"}], exports=[entry])
        self.assertEqual(result["matches"][0]["exportStatus"], "unknown")
        with self.assertRaisesRegex(ValueError, "more than one"):
            search("地方各级", self.law, self.edition, "3", syntax=[quote, quote])

    def test_batch_uses_one_archive_and_keeps_each_terms_page(self):
        with patch("earlier_term_occurrences.archive", wraps=self.fixture_archive) as reader:
            result = search_many(["地方", "地方各级", "统一领导"], self.law, self.edition,
                                 "3", before_paragraph=4, page=2, page_size=1)
        reader.assert_called_once_with(self.law, self.edition)
        self.assertIn("统一领导", result["currentQuotation"])
        self.assertEqual([q["matchCount"] for q in result["queries"]], [2, 2, 0])
        self.assertEqual([[(m["article"], m["paragraph"]) for m in q["matches"]]
                          for q in result["queries"]], [[("3", "2")], [("3", "2")], []])

    def test_search_runs_through_the_actual_end_of_each_edition(self):
        for edition, before, flag_article in (("2000-01-01", 9, 7), (self.edition, 12, 10)):
            with self.subTest(edition=edition):
                result = search("标志", self.law, edition, str(before))
                self.assertIn((str(flag_article), "1"),
                              {(m["article"], m["paragraph"]) for m in result["matches"]})
                with self.assertRaisesRegex(ValueError, "not found"):
                    search("标志", self.law, edition, str(before + 1))

    def test_fail_closed_on_unknown_archive_or_address(self):
        with self.assertRaisesRegex(ValueError, "exact registered"):
            search("地方", self.law, "2020-07-03", "3")
        with self.assertRaisesRegex(ValueError, "not found"):
            search("地方", self.law, self.edition, "999")
        with self.assertRaisesRegex(ValueError, "no unique"):
            search("地方", "unregistered", self.edition, "3")
        self.assertLess(address("2"), address("2_1"))
        self.assertLess(address("2_1"), address("3"))


if __name__ == "__main__":
    unittest.main()
