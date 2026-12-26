"""Exercise the shared Lean lookup diagnostics against real norm data.

Run explicitly: python3 scripts/tests/norm_verify_lookup_e2e.py
This test is opt-in because it builds Lean dependencies, potentially including
large national modules; default unittest discovery must not trigger that build.
"""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
LEAN = r'''
import CnLawNormVerify.Pairing

open CnLaw CnLaw.LawSource NormSemanticsPilot

private def atPosition (p : Provision) (i : Item) : Bool :=
  i.loc.sec.articleId == p.article && i.loc.path == p.paragraph

private def emit (label : String) (p : Provision) (s : Snapshot) : IO Unit :=
  IO.println (label ++ "=" ++ pairingReason (lookup p s))

def main : IO Unit := do
  IO.println ("baseline=" ++ pairingReason (lookup art192p1 civilCode))
  let [first] := civilCode.items.filter (atPosition art192p1)
    | throw (IO.userError "expected exactly one real Art. 192(1) item")
  let [second] := civilCode.items.filter (atPosition art192p2)
    | throw (IO.userError "expected exactly one real Art. 192(2) item")
  let unread := { first with read := false }
  let empty := { first with rules := [] }
  let invalid := { first with loc := { first.loc with idx := none } }
  let foreignSec := { first.loc.sec with lawId := "fixture-other-law" }
  let foreignItem := { first with loc := { first.loc with sec := foreignSec } }
  let otherSec := { first.loc.sec with articleSuffix := 1 }
  let otherArticle := { first with loc := { first.loc with sec := otherSec } }
  let decoys := [second, invalid, foreignItem, otherArticle]
  let missing := { civilCode with items := decoys }
  let unique := { civilCode with items := first :: decoys }
  let duplicate := { civilCode with items := [first, first] }
  let mixed := { civilCode with items := [first, unread] }

  emit "wrongEdition" art192p1 { civilCode with edition := "fixture-other-edition" }
  emit "wrongLaw" { art192p1 with law := .registered "fixture-other-law" } civilCode
  emit "unregisteredLaw" { art192p1 with law := .pending civilCode.law "中华人民共和国民法典" } civilCode
  emit "missing" art192p1 missing
  emit "missingReversed" art192p1 { missing with items := missing.items.reverse }
  emit "duplicate" art192p1 duplicate
  emit "unread" art192p1 { civilCode with items := [unread] }
  emit "empty" art192p1 { civilCode with items := [empty] }
  emit "unreadEmpty" art192p1 { civilCode with items := [{ empty with read := false }] }
  emit "unique" art192p1 unique
  emit "uniqueReversed" art192p1 { unique with items := unique.items.reverse }
  emit "fullReversed" art192p1 { civilCode with items := civilCode.items.reverse }
  emit "mixed" art192p1 mixed
  emit "mixedReversed" art192p1 { mixed with items := mixed.items.reverse }
  emit "wrongEditionDuplicate" art192p1 { duplicate with edition := "fixture-other-edition" }
'''


class NormVerifyLookupE2ETests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lake is required for the article report")
    def test_missing_pursuit_rule_affects_only_its_sentence(self):
        from generation import build_norm_verify as verify

        registrations = verify.with_validity_snapshots(json.loads(verify.REGISTRATIONS.read_text()))
        sources = verify.registered_sources(registrations)
        bindings = verify.discover_bindings(registrations)
        discovered = verify.resolve_discovered(bindings, sources, registrations)

        def report():
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "report.json"
                verify.report_article_coverage(bindings, discovered, sources, "HEAD", str(path),
                                               selected_modules=[verify.RULE_OWNER])
                articles = json.loads(path.read_text())["articles"]
            article, = [a for a in articles if (a["law"], a["edition"], a["article"]) ==
                        ("cn_01_001", "2018-03-11", 5)]
            rows = article["sentenceComparisons"]
            self.assertEqual(len(rows), 6)
            by_key = {}
            for row in rows:
                key, = row["sentenceKeys"]
                self.assertNotIn(key, by_key)
                by_key[key] = row
            return by_key

        first = "source.«cn_01_001:2018-03-11:5:4».1"
        second = "source.«cn_01_001:2018-03-11:5:4».2"
        baseline = report()
        self.assertEqual(baseline[first]["status"], "agrees")
        self.assertEqual(baseline[second]["status"], "differs")
        render = verify.render_snapshot

        def without_pursuit(source):
            # Change only the in-memory Lean fixture after resolving real imports.
            if (source["law"], source["edition"]) == ("cn_01_001", "2018-03-11"):
                items = f'''({source["items"]}.map fun item =>
    if item.loc.sec.articleId == .ordinary 5 then
      {{ item with rules := item.rules.filter (·.quote != "一切违反宪法和法律的行为，必须予以追究。") }}
    else item)'''
                source = dict(source, items=items)
            return render(source)

        with patch.object(verify, "render_snapshot", without_pursuit):
            changed = report()
        self.assertEqual(changed, {**baseline, second: dict(baseline[second], status="unavailable")})

    @unittest.skipUnless(shutil.which("lake"), "Lake is required for Lean lookup E2E")
    def test_pairing_reason(self):
        # Pairing need not be imported by the library's root module.
        self.run_lake("build", "CnLawNormVerify.Pairing", timeout=600)
        with tempfile.TemporaryDirectory(prefix="norm-lookup-") as tmp:
            source = Path(tmp) / "LookupRegression.lean"
            source.write_text(LEAN, encoding="utf-8", newline="\n")
            stdout = self.run_lake("env", "lean", "--run", str(source), timeout=120)

        self.assertEqual(stdout.splitlines(), [
            "baseline=candidates",
            "wrongEdition=unavailableEdition",
            "wrongLaw=unavailableEdition",
            "unregisteredLaw=unregisteredLaw",
            "missing=missingPosition",
            "missingReversed=missingPosition",
            "duplicate=ambiguousPosition",
            "unread=unreadPosition",
            "empty=emptyRules",
            "unreadEmpty=unreadPosition",
            "unique=candidates",
            "uniqueReversed=candidates",
            "fullReversed=candidates",
            "mixed=ambiguousPosition",
            "mixedReversed=ambiguousPosition",
            "wrongEditionDuplicate=unavailableEdition",
        ])

    def run_lake(self, *args, timeout):
        result = subprocess.run(
            ["lake", *args], cwd=ROOT, capture_output=True,
            encoding="utf-8", timeout=timeout,
        )
        self.assertEqual(result.returncode, 0, (
            f"lake {args!r} failed ({result.returncode})\n"
            f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        ))
        return result.stdout


if __name__ == "__main__":
    unittest.main()
