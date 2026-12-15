"""Regression cases for pre-sampling pairing across source revisions."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pair_semantic_mutants import pair_module

SOURCE = """def cutoff (a b : Nat) : Bool :=
  if a < b then
    if a < b then true else false
  else false
"""


class PairTests(unittest.TestCase):
    def test_move_and_repeat(self):
        result = pair_module("Trial.lean", SOURCE, "-- moved\n" + SOURCE)
        edits = [p for p in result["pairs"] if p["original"] == "<" and p["replacement"] == "≤"]
        self.assertEqual([p["ordinal"] for p in edits], [1, 2])
        for pair in edits:
            self.assertEqual(pair["before"]["line"] + 1, pair["after"]["line"])
            self.assertNotEqual(pair["before"]["fingerprint"], pair["after"]["fingerprint"])

    def test_same_size_different_declaration(self):
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            pair_module("Trial.lean", SOURCE, SOURCE.replace("cutoff", "other"))

    def test_same_operation_changed_operands(self):
        line = "def cutoff (a b : Nat) : Prop := a < b\n"
        with self.assertRaisesRegex(ValueError, "changed line"):
            pair_module("Trial.lean", line, line.replace("a < b", "b < a"))

    def test_missing_repeated_edit(self):
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            pair_module("Trial.lean", SOURCE, SOURCE.replace("if a < b then true else false", "true"))
