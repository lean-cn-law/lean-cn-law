from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))


class SourceConcordanceTests(unittest.TestCase):
    def test_same_independent_items_produce_unique_ordered_character_ranges(self):
        from verification.generate_constitution_historical_corpus import numbered_ranges
        row = {"numbered_groups": [
            {"paragraph": "a", "sentence": 1, "path": [3, 5], "items": ["Is this covered?", "Yes."]}
        ]}
        sentences = [("a",1,"Is this covered? Yes."),("b",1,"A second paragraph.")]
        self.assertEqual(numbered_ranges(row,sentences),
                         (("a",1,(3,5,1),0,16),("a",1,(3,5,2),17,21)))
        for malformed in ([("a",1,"Is this covered? No.")],
                          [("a",1,"Is this covered? Yes. Is this covered? Yes.")]):
            with self.assertRaises(ValueError):
                numbered_ranges(row,malformed)
        row["numbered_groups"] *= 2
        with self.assertRaisesRegex(ValueError,"duplicate"):
            numbered_ranges(row,sentences)
