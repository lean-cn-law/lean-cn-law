"""Compile the public result contracts against the actual semantics modules."""

import re
import subprocess
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CONTRACTS = ROOT / "tests/semantics/ReviewOutputs.lean"


sys.path.insert(0, str(ROOT / "scripts"))
from semantic_mutation_check import mask_lean_source  # noqa: E402


IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(CnLaw\.[A-Za-z0-9_.]+)\s*$"
)


def parse_cnlaw_imports(text: str) -> list[str]:
    """Read the contract's one-line imports after masking Lean comments and literals."""
    masked = mask_lean_source(text, referent_docs={})
    return [m.group(1) for line in masked.splitlines() if (m := IMPORT_RE.match(line))]


class ReviewOutputTests(unittest.TestCase):
    def test_import_parser_handles_lean_import_variants(self):
        text = "import CnLaw.A -- trailing comment\n  public import CnLaw.B.C\nprivate import Other.D\n-- import CnLaw.No\n"
        self.assertEqual(parse_cnlaw_imports(text), ["CnLaw.A", "CnLaw.B.C"])

    def test_import_parser_masks_nested_comments_and_literals(self):
        text = (
            "/- outer\n/- nested -/\nimport CnLaw.NoSuchModule\n-/\n"
            "import CnLaw.A /- harmless -/\n"
            "public /- interleaved -/ meta import CnLaw.B\n"
            'def s := "not a /- comment\nimport CnLaw.Hidden\n"\n'
            'def raw := r#"quoted "\nimport CnLaw.Fake\n"#\n'
        )
        self.assertEqual(parse_cnlaw_imports(text), ["CnLaw.A", "CnLaw.B"])

    def test_contract_imports_survive_comment_edits(self):
        original = CONTRACTS.read_text(encoding="utf-8")
        expected = parse_cnlaw_imports(original)
        self.assertTrue(expected)
        prefix = "/- outer /- nested -/\nimport CnLaw.NoSuchReviewContractModule\n-/\n"
        self.assertEqual(parse_cnlaw_imports(prefix + original), expected)
        annotated = original.replace(expected[0], expected[0] + " /- harmless -/", 1)
        self.assertNotEqual(annotated, original)
        self.assertEqual(parse_cnlaw_imports(annotated), expected)

    def test_public_result_contracts(self):
        imports = parse_cnlaw_imports(CONTRACTS.read_text(encoding="utf-8"))
        self.assertTrue(imports)
        subprocess.run(["lake", "build", *imports], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", str(CONTRACTS)], cwd=ROOT, check=True)
