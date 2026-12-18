"""Offline unit tests for scripts/preflight_pr.py."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import preflight_pr  # noqa: E402


class PreflightHygieneTests(unittest.TestCase):
    def test_uncommitted_semantics_file_fails_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CnLaw/Semantics/Social/Demo/Rule.lean"
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text("theorem ok : True := trivial\n", encoding="utf-8", newline="\n")
            res = preflight_pr.check_hygiene(
                root,
                {
                    "committed": [],
                    "uncommitted": ["CnLaw/Semantics/Social/Demo/Rule.lean"],
                    "all": ["CnLaw/Semantics/Social/Demo/Rule.lean"],
                },
            )
            self.assertEqual(res.status, "FAIL")
            self.assertTrue(any("Uncommitted changes under CnLaw/Semantics/" in item for item in res.items))

    def test_bom_crlf_hotspot_and_missing_bilingual_pair_fail(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p1 = root / "docs/mapping/social/demo.md"
            p1.parent.mkdir(parents=True, exist_ok=True)
            p1.write_bytes(b"\xef\xbb\xbf# Demo\r\n")
            p2 = root / "CnLaw.lean"
            p2.write_text("import CnLaw.Kernel.Basic\n", encoding="utf-8", newline="\n")
            res = preflight_pr.check_hygiene(
                root,
                {
                    "committed": ["docs/mapping/social/demo.md", "CnLaw.lean"],
                    "uncommitted": [],
                    "all": ["docs/mapping/social/demo.md", "CnLaw.lean"],
                },
            )
            self.assertEqual(res.status, "FAIL")
            joined = "\n".join(res.items)
            self.assertIn("UTF-8 BOM", joined)
            self.assertIn("CRLF", joined)
            self.assertIn("hotspot", joined)
            self.assertIn("docs/en/mapping/social/demo.md", joined)

    def test_clean_bilingual_committed_changes_pass_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in (
                "CnLaw/Semantics/Social/Demo/Rule.lean",
                "docs/mapping/social/demo.md",
                "docs/en/mapping/social/demo.md",
            ):
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("ok\n", encoding="utf-8", newline="\n")
            res = preflight_pr.check_hygiene(
                root,
                {
                    "committed": [
                        "CnLaw/Semantics/Social/Demo/Rule.lean",
                        "docs/mapping/social/demo.md",
                        "docs/en/mapping/social/demo.md",
                    ],
                    "uncommitted": [],
                    "all": [
                        "CnLaw/Semantics/Social/Demo/Rule.lean",
                        "docs/mapping/social/demo.md",
                        "docs/en/mapping/social/demo.md",
                    ],
                },
            )
            self.assertEqual(res.status, "PASS")


class StaticPitfallScannerTests(unittest.TestCase):
    def test_warns_on_established_only_factstatus_and_kleene_prose_contradiction(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CnLaw/Semantics/Social/Demo/Rule.lean"
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text(
                "open CnLaw.Organization\n"
                "@[legal_model] def rule (a b : FactStatus) : FactStatus := a.and b\n"
                "theorem rule_iff (a b : FactStatus) : rule a b = .established ↔ a = .established ∧ b = .established := by\n"
                "  cases a <;> cases b <;> decide\n",
                encoding="utf-8",
                newline="\n",
            )
            doc = root / "docs/mapping/social/demo.md"
            doc.parent.mkdir(parents=True, exist_ok=True)
            doc.write_text(
                "# Demo\n\n任一项未定则整体返回未定。\n",
                encoding="utf-8",
                newline="\n",
            )
            res = preflight_pr.scan_static_pitfalls(
                root, ["CnLaw/Semantics/Social/Demo/Rule.lean", "docs/mapping/social/demo.md"]
            )
            self.assertEqual(res.status, "WARN")
            joined = "\n".join(res.items)
            self.assertIn("= .negated ↔", joined)
            self.assertIn("strong Kleene", joined)

    def test_complete_three_valued_proof_and_qualified_prose_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CnLaw/Semantics/Social/Demo/Rule.lean"
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text(
                "open CnLaw.Organization\n"
                "@[legal_model] def rule (a b : FactStatus) : FactStatus := a.and b\n"
                "theorem rule_iff (a b : FactStatus) : rule a b = .established ↔ a = .established ∧ b = .established := by\n"
                "  exact FactStatus.and_eq_established_iff a b\n"
                "theorem rule_negated_iff (a b : FactStatus) : rule a b = .negated ↔ a = .negated ∨ b = .negated := by\n"
                "  exact FactStatus.and_eq_negated_iff a b\n",
                encoding="utf-8",
                newline="\n",
            )
            doc = root / "docs/mapping/social/demo.md"
            doc.parent.mkdir(parents=True, exist_ok=True)
            doc.write_text(
                "# Demo\n\n无明确否定且任一项未定时整体保持未定。\n",
                encoding="utf-8",
                newline="\n",
            )
            res = preflight_pr.scan_static_pitfalls(
                root, ["CnLaw/Semantics/Social/Demo/Rule.lean", "docs/mapping/social/demo.md"]
            )
            self.assertEqual(res.status, "PASS", res.items)

    def test_legal_auxiliary_bypass_fails_static_scan(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CnLaw/Semantics/Social/Demo/Bypass.lean"
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text(
                '@[legal_auxiliary "a"] def f1 : Nat := 1\n'
                '@[legal_auxiliary "b"] def f2 : Nat := 2\n'
                '@[legal_auxiliary "c"] def f3 : Nat := 3\n',
                encoding="utf-8",
                newline="\n",
            )
            res = preflight_pr.scan_static_pitfalls(root, ["CnLaw/Semantics/Social/Demo/Bypass.lean"])
            self.assertEqual(res.status, "FAIL")
            self.assertTrue(any("0 `@[legal_model]`" in item for item in res.items))

    def test_coverage_overlap_warning_against_existing_shards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cov = root / "data/semantic_coverage"
            cov.mkdir(parents=True, exist_ok=True)
            (cov / "existing.json").write_text(
                json.dumps([{"law_id": "cn_04_026", "article": "68", "module": "M", "theorem": "t1"}]) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            (cov / "new_pr.json").write_text(
                json.dumps([{"law_id": "cn_04_026", "article": "68", "module": "M2", "theorem": "t2"}]) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            res = preflight_pr.scan_static_pitfalls(root, ["data/semantic_coverage/new_pr.json"])
            self.assertEqual(res.status, "WARN")
            self.assertTrue(any("cn_04_026#68" in item for item in res.items))


class PreflightOrchestrationTests(unittest.TestCase):
    def test_run_preflight_fast_chains_all_expected_checks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "CnLaw/Semantics/Social/Demo/Rule.lean"
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text("@[legal_model] def ok : Nat := 1\n", encoding="utf-8", newline="\n")
            seen_cmds: list[list[str]] = []

            def fake_run(cmd: list[str], cwd: Path) -> tuple[int, str]:
                seen_cmds.append(cmd)
                return 0, "survived=0\n"

            with (
                patch.object(preflight_pr, "resolve_base_sha", return_value="a" * 40),
                patch.object(
                    preflight_pr,
                    "collect_git_changes",
                    return_value={
                        "committed": ["CnLaw/Semantics/Social/Demo/Rule.lean"],
                        "uncommitted": [],
                        "all": ["CnLaw/Semantics/Social/Demo/Rule.lean"],
                    },
                ),
                patch.object(preflight_pr, "_run_subprocess", side_effect=fake_run),
            ):
                code, results = preflight_pr.run_preflight(root, "origin/main", fast=True)

            self.assertEqual(code, 0, results)
            joined_cmds = [" ".join(c) for c in seen_cmds]
            self.assertTrue(any("verify_all.py --stage topic --base" in c for c in joined_cmds))
            self.assertTrue(any("theorem_map_build.py --check-topic --base" in c for c in joined_cmds))
            self.assertTrue(any("check_semantics_conformance.py --base" in c for c in joined_cmds))
            self.assertTrue(any("build_norm_verify.py --required-base" in c for c in joined_cmds))
            self.assertTrue(any("test_human_readability.py" in c for c in joined_cmds))
            self.assertTrue(any("semantic_mutation_check.py --file CnLaw/Semantics/Social/Demo/Rule.lean" in c for c in joined_cmds))


if __name__ == "__main__":
    unittest.main()
