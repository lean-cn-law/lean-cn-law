from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification.check_sentence_sources import verify_positions


class SourceConcordanceTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            {"article": "2-1", "edition": "1901-01-01", "paragraph": "a",
             "ordinal": 1, "quotation": "Is this covered? Yes.",
             "item_groups": [["Is this covered?", "Yes."]],
             "item_sources": [[[3, 5, 1], "Is this covered?"], [[3, 5, 2], "Yes."]]},
            {"article": "2-1", "edition": "1901-01-01", "paragraph": "b",
             "ordinal": 1, "quotation": "A second paragraph."},
        ]

    def archive(self, article):
        self.assertEqual(article, "2-1")
        return [{"edition": "1901-01-01", "paragraphs": [
            {"address": "a", "sentences": ["Is this covered? Yes."]},
            {"address": "b", "sentences": ["A second paragraph."]},
        ], "numbered_groups": [
            {"paragraph": "a", "sentence": 1, "path": [3, 5], "items": ["Is this covered?", "Yes."]},
        ]}]

    def check(self, rows):
        return verify_positions(rows, {"2-1"}, self.archive)

    def test_independent_sentences_and_nested_item_addresses(self):
        self.assertEqual(self.check(self.rows), (2, 2))

    def test_unchanged_text_cannot_mask_wrong_location(self):
        rows = deepcopy(self.rows)
        rows[0]["item_sources"][1][0] = [3, 7, 2]
        with self.assertRaisesRegex(ValueError, "Declared item addresses"):
            self.check(rows)
        for field, value in (("edition", "1902-01-01"), ("paragraph", "c"), ("ordinal", 2)):
            with self.subTest(field=field):
                rows = deepcopy(self.rows)
                rows[0][field] = value
                with self.assertRaisesRegex(ValueError, "Source mismatch"):
                    self.check(rows)

    def test_duplicate_and_missing_sentences_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate declared sentence"):
            self.check(self.rows + [self.rows[0]])
        with self.assertRaisesRegex(ValueError, "Source mismatch"):
            self.check(self.rows[:1])

    def test_same_independent_items_produce_unique_ordered_character_ranges(self):
        from verification.generate_constitution_historical_corpus import numbered_ranges
        row = self.archive("2-1")[0]
        sentences = [(r["paragraph"],r["ordinal"],r["quotation"]) for r in self.rows]
        self.assertEqual(numbered_ranges(row,sentences),
                         (("a",1,(3,5,1),0,16),("a",1,(3,5,2),17,21)))
        for malformed in ([("a",1,"Is this covered? No.")],
                          [("a",1,"Is this covered? Yes. Is this covered? Yes.")]):
            with self.assertRaises(ValueError):
                numbered_ranges(row,malformed)
        row["numbered_groups"] *= 2
        with self.assertRaisesRegex(ValueError,"duplicate"):
            numbered_ranges(row,sentences)
