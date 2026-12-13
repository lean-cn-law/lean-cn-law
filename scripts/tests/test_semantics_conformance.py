"""Regression probes for the compiled architecture audit, using isolated fixture modules."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
MODULE = "CnLaw.Semantics.Shared.ArchitectureTestFixture"


class ConformanceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", "CnLaw.Kernel.LegalModel.Attributes"], cwd=ROOT, check=True)

    def audit(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / (MODULE.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True)
            for entry in (ROOT / ".lake/build/lib/lean/CnLaw").iterdir():
                if entry.name != "Semantics":
                    (root / "CnLaw" / entry.name).symlink_to(entry)
            source.write_text("import CnLaw.Kernel.LegalModel.Attributes\nopen CnLaw\n" + body)
            subprocess.run(["lake", "env", "lean", "--root=" + tmp, "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=ROOT, check=True, capture_output=True, text=True)
            driver = root / "Audit.lean"
            driver.write_text("import " + MODULE + "\n" +
                              "import CnLawNormVerify.Conformance\n" +
                              f'\n#eval auditSemantics ["{MODULE}"] "{tmp}"\n')
            env = os.environ.copy()
            env["LEAN_PATH"] = tmp + os.pathsep + subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
            return subprocess.run(["lean", str(driver)], cwd=ROOT, env=env,
                                  capture_output=True, text=True)

    def test_shared_requires_classification_and_bound_models(self):
        result = self.audit('''
namespace Probe
def unbound : Nat := 3
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_model] def markedButUnbound : Nat := 7
private def privateUnbound : Nat := 8
end Probe
''')
        self.assertNotEqual(result.returncode, 0)
        for message in ("Probe.unbound: unclassified", "Probe.markedButUnbound: no complete",
                        "privateUnbound: unclassified", "REVIEW auxiliary Probe.helper"):
            self.assertIn(message, result.stdout)

    def test_pending_source_and_pure_helper(self):
        result = self.audit('''
namespace Probe
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_source] def pendingSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
end Probe
''')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_complete_model_and_missing_reading(self):
        body = """
namespace Probe
@[legal_model] def threshold : Nat := 3
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
     methods := [.literal]
     conclusion := "Synthetic threshold"
     scopeNote := "Synthetic scope" }, threshold⟩
end Probe
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace('conclusion := "Synthetic threshold"', 'conclusion := ""'))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("incomplete interpretation/source", bad.stdout)

    def test_enumeration_requires_exact_source_bound_mapping(self):
        body = """
namespace Probe
@[legal_model] def listed : List Nat := [1, 2]
@[legal_model] def binding : LegalModel (List Nat) :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "one and two"⟩
     methods := [.literal]
     conclusion := "Two enumerated values"
     scopeNote := "Synthetic scope" }, listed⟩
"""
        mapping = """
@[legal_model] def completeMap : LegalModel.EnumerationMapping binding :=
  { entries := [("one", [1]), ("two", [2])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }
"""
        good = self.audit(body + mapping + "end Probe")
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        absent = self.audit(body + "end Probe")
        self.assertNotEqual(absent.returncode, 0)
        self.assertIn("missing complete EnumerationMapping", absent.stdout)
        alias = self.audit(body.replace("@[legal_model] def binding : LegalModel (List Nat) :=",
            '@[legal_auxiliary "type alias"] abbrev Values := List Nat\n@[legal_model] def binding : LegalModel Values :=') + "end Probe")
        self.assertNotEqual(alias.returncode, 0)
        self.assertIn("missing complete EnumerationMapping", alias.stdout)
        wrong = self.audit(body + mapping.replace('"two"', '"three"') + "end Probe")
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn("canonical terms missing from model quotation", wrong.stdout)
        # The Lean kernel rejects a partial table before the architecture audit.
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body + mapping.replace(', ("two", [2])', '') + "end Probe")
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body + mapping.replace('("two", [2])', '("two", [1])') + "end Probe")
        with self.assertRaises(subprocess.CalledProcessError):
            self.audit(body.replace("[1, 2]", "[1, 1]") + mapping.replace('("two", [2])', '("two", [1])') + "end Probe")
        wrong_model = body + """
@[legal_model] def secondBinding : LegalModel (List Nat) :=
  ⟨binding.reading, [1, 2]⟩
"""
        wrong = self.audit(wrong_model + mapping + "end Probe")
        self.assertNotEqual(wrong.returncode, 0)
        self.assertIn("Probe.secondBinding: missing complete EnumerationMapping", wrong.stdout)

    def test_theorem_statement_must_trace_to_model_or_auxiliary_reason(self):
        orphan = self.audit("theorem orphan : (1 : Nat) = 1 := rfl")
        self.assertNotEqual(orphan.returncode, 0)
        self.assertIn("theorem statement has no bound legal model", orphan.stdout)
        good = self.audit('@[legal_auxiliary "pure arithmetic lemma"] theorem helper : (1 : Nat) = 1 := rfl')
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        model = self.audit("""
@[legal_model] def threshold : Nat := 3
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
     methods := [.literal]
     conclusion := "Synthetic threshold"
     scopeNote := "Synthetic scope" }, threshold⟩
theorem boundProperty : threshold = 3 := rfl
""")
        self.assertEqual(model.returncode, 0, model.stdout + model.stderr)

    def test_incomplete_source(self):
        result = self.audit('''
@[legal_source] def badSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
''')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("incomplete source anchor", result.stdout)


if __name__ == "__main__":
    unittest.main()
