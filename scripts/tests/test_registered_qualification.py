from pathlib import Path
import os
import sys
import tempfile
import subprocess
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification import registered_qualification as runner


class RegisteredQualificationTests(unittest.TestCase):
    def test_source_selection_uses_real_registry_and_tracked_paths(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            paths = [root / "CnLaw/Semantics/Example/Tests/Actual.lean",
                     root / "CnLaw/Semantics/Other/Tests/Actual.lean"]
            for path, tag in zip(paths, ["source-proof", "other-proof"], strict=True):
                path.parent.mkdir(parents=True)
                path.write_text(f"-- @audit-tag {tag}\n#guard true\n", encoding="utf-8")
            registry = root / "scripts/verification/audit_cases.json"
            registry.parent.mkdir(parents=True)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "CnLaw", "scripts"], cwd=root, check=True)
            selected = runner.select_audits("other-proof,source-proof", root=root)
            self.assertEqual([a.file for a in selected], list(reversed(paths)))
            for bad in ("", "source-proof,", "source-proof,source-proof", "--help",
                        "source-proof;echo bad", "../source-proof", "unknown"):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    runner.select_audits(bad, root=root)
            registry.write_text('{"standalone": [], "external": {"source-proof": [{"build": ["CnLaw.Semantics.Example.Tests.Actual"]}]}}', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "external audit not supported"):
                runner.select_audits("source-proof", root=root)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            subprocess.run(["git", "rm", "--cached", "-f", "--", str(paths[0])],
                           cwd=root, check=True, capture_output=True)
            with self.assertRaisesRegex(ValueError, "invalid selected"):
                runner.select_audits("source-proof", root=root)

    def test_exact_source_before_selection_and_original_runner(self):
        sha = "a" * 40
        env = {"APPROVED_SEMANTIC_SHA": sha, "GITHUB_SHA": sha,
               "GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law",
               "GITHUB_EVENT_NAME": "workflow_dispatch",
               "REGISTERED_SEMANTIC_TAGS": "source-proof"}
        audit = runner.Audit(runner.ROOT / "AnAudit.lean", "source-proof")
        with patch.dict(os.environ, env, clear=True), \
             patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
             patch.object(runner, "select_audits", return_value=[audit]) as select, \
             patch.object(runner, "resolve_packages") as packages, \
             patch.object(runner, "run_audits") as run:
            runner.main()
            select.assert_called_once_with("source-proof", root=runner.ROOT)
            packages.assert_called_once()
            run.assert_called_once_with([audit], root=runner.ROOT)
        for overrides, outputs in (
            ({"GITHUB_REPOSITORY": "fork/repo"}, []),
            ({"GITHUB_EVENT_NAME": "pull_request"}, []),
            ({"APPROVED_SEMANTIC_SHA": "b"*40}, []),
            ({"APPROVED_SEMANTIC_SHA": "branch", "GITHUB_SHA": "branch"}, []),
            ({}, ["b"*40+"\n"]),
            ({}, [sha+"\n", "M source\n"]),
        ):
            with patch.dict(os.environ, {**env, **overrides}, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=outputs), \
                 patch.object(runner, "select_audits") as select, \
                 patch.object(runner, "resolve_packages") as packages, \
                 patch.object(runner, "run_audits") as run, \
                 self.assertRaises(ValueError):
                runner.main()
                select.assert_not_called()
                packages.assert_not_called()
                run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
