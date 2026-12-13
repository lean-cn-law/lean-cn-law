"""Cross-check explicit Lean theorem names used to generate audit inventories."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from sync_registry import scan_public_theorems_in_source  # noqa: E402
from verification.verify_national import collect_declared_theorems  # noqa: E402


class TheoremInventoryTests(unittest.TestCase):
    def check_names(self, source: str, expected: set[str]) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            with self.subTest(scanner="registry"):
                self.assertCountEqual(scan_public_theorems_in_source(source), expected)
            with self.subTest(scanner="national"):
                self.assertEqual(collect_declared_theorems([path]), expected)

    def test_attribute_spacing(self):
        for gap in (" ", ""):
            with self.subTest(gap=gap):
                self.check_names(f"@[simp]{gap}theorem probe : (1 : Nat) = 1 := rfl\n", {"probe"})

    def test_distinct_prime_suffix(self):
        self.check_names("theorem probe : True := trivial\ntheorem probe' : True := trivial\n",
                         {"probe", "probe'"})

    def test_full_names(self):
        self.check_names(
            "namespace Outer.Inner\ntheorem nested : True := trivial\nend Outer.Inner\n"
            "theorem Outer.qualified : True := trivial\n"
            "theorem valid₂ : True := trivial\ntheorem «two words» : True := trivial\n",
            {"Outer.Inner.nested", "Outer.qualified", "valid₂", "«two words»"},
        )
