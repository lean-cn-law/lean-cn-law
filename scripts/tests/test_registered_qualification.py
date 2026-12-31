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
            with patch.object(runner, "registered_groups", wraps=runner.registered_groups) as groups:
                selected = runner.select_audits("other-proof,source-proof", root=root)
                groups.assert_called_once_with(root)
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

    def test_explicit_external_mode_preserves_registry_and_fixed_tree(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            source = root / "CnLaw/Semantics/Example/Tests/Actual.lean"
            script = root / "scripts/check_example.py"
            registry = root / "scripts/verification/audit_cases.json"
            for path, text in ((source, "-- @audit-tag exact-external\n#guard true\n"),
                               (script, "print('fixture')\n"),
                               (registry, '{"external":{"exact-external":[{"build":["CnLaw.Semantics.Example.Tests.Actual"]},{"script":"scripts/check_example.py"}]}}')):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "CnLaw", "scripts"], cwd=root, check=True)
            with self.assertRaisesRegex(ValueError, "external audit not supported"):
                runner.select_audits("exact-external", root=root)
            self.assertEqual(runner.select_audits("exact-external", allow_external=True, root=root),
                             [runner.Audit(source, "exact-external")])
            expected = [["lake", "build", "CnLaw.Semantics.Example.Tests.Actual"],
                        [sys.executable, "scripts/check_example.py"]]
            self.assertEqual(runner.selected_external_commands("exact-external", root=root), expected)
            with self.assertRaisesRegex(ValueError, "requires registered tags"):
                runner.select_audits("", sources=source.relative_to(root).as_posix(),
                                     allow_external=True, root=root)
            subprocess.run(["git", "rm", "--cached", "-f", "--", str(script)],
                           cwd=root, check=True, capture_output=True)
            with self.assertRaisesRegex(ValueError, "not tracked in reviewed tree"):
                runner.selected_external_commands("exact-external", root=root)

    def test_reviewed_external_only_tag_does_not_change_required_lean_roster(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            script = root / "scripts/check_example.py"
            registry = root / "scripts/verification/audit_cases.json"
            (root / "CnLaw/Semantics").mkdir(parents=True)
            for path, content in ((script, "print('fixture')\n"),
                                  (registry, '{"external":{"overlay":[{"script":"scripts/check_example.py","args":["--check"]}]}}')):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "scripts"], cwd=root, check=True)
            with self.assertRaises(ValueError):
                runner.select_audits("overlay", root=root)
            self.assertEqual(runner.select_audits("overlay", allow_external=True, root=root), [])
            self.assertEqual(runner.selected_external_commands("overlay", root=root),
                             [[sys.executable, "scripts/check_example.py", "--check"]])
            with self.assertRaises(ValueError):
                runner.select_audits("unknown", allow_external=True, root=root)
            subprocess.run(["git", "rm", "--cached", "-f", "--", str(script)], cwd=root, check=True)
            with self.assertRaisesRegex(ValueError, "not tracked in reviewed tree"):
                runner.selected_external_commands("overlay", root=root)

    def test_external_mode_executes_same_registry_commands_and_preserves_failure(self):
        sha = "a" * 40
        audit = runner.Audit(runner.ROOT / "CnLaw/Semantics/Example/Tests/Actual.lean", "exact-external")
        env = {"APPROVED_SEMANTIC_SHA": sha, "GITHUB_SHA": sha,
               "GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law", "GITHUB_EVENT_NAME": "workflow_dispatch",
               "REGISTERED_SEMANTIC_TAGS": "exact-external", "REGISTERED_SEMANTIC_EXTERNAL": "true"}
        commands = [["lake", "build", "Example"], [sys.executable, "scripts/check_example.py"]]
        for failure in (None, "audit", "external"):
            with patch.dict(os.environ, env, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
                 patch.object(runner, "select_audits", return_value=[audit]) as select, \
                 patch.object(runner, "selected_external_commands", return_value=commands), \
                 patch.object(runner, "resolve_packages"), patch.object(runner, "build") as build, \
                 patch.object(runner, "run_audits", side_effect=RuntimeError("audit failed") if failure=="audit" else None) as run, \
                 patch.object(runner, "run_external_commands", side_effect=RuntimeError("external failed") if failure=="external" else None) as external:
                if failure:
                    with self.assertRaisesRegex(RuntimeError, "failed"): runner.main()
                else:
                    runner.main()
                select.assert_called_once_with("exact-external", sources="", allow_external=True, root=runner.ROOT)
                run.assert_called_once_with([audit], root=runner.ROOT, collect_failures=True)
                if failure=="audit": external.assert_not_called()
                else: external.assert_called_once_with(commands, root=runner.ROOT)
                build.assert_not_called()
        for bad in ({"REGISTERED_SEMANTIC_EXTERNAL": "yes"},
                    {"REGISTERED_SEMANTIC_ORDINARY": "true"},
                    {"REGISTERED_SEMANTIC_SOURCES": "anything"}):
            with patch.dict(os.environ, {**env, **bad}, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
                 patch.object(runner, "resolve_packages") as resolve, self.assertRaises(ValueError):
                runner.main()
                resolve.assert_not_called()

    def test_stable_data_external_checks_reuse_required_core_verifier(self):
        from verification import check_stable_data
        sources = [Path("Producer1.lean"), Path("Producer2.lean")]
        with patch.object(check_stable_data, "stable_data_programs", return_value=sources), \
             patch.object(check_stable_data, "check_no_sorry_or_custom_axiom") as purity, \
             patch.object(check_stable_data, "run_stable_data_checks") as run:
            check_stable_data.main()
            purity.assert_called_once_with(sources)
            run.assert_called_once_with()
            purity.side_effect = RuntimeError("forbidden proof")
            run.reset_mock()
            with self.assertRaisesRegex(RuntimeError, "forbidden proof"):
                check_stable_data.main()
            run.assert_not_called()

    def test_exact_registered_module_selects_one_without_changing_tag_roster(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            paths = ["CnLaw/Semantics/Example/Tests/Actual.lean",
                     "CnLaw/Semantics/Example/Tests/Other.lean"]
            support = "CnLaw/Semantics/Example/Tests/Support.lean"
            for name in paths + [support]:
                file = root / name
                file.parent.mkdir(parents=True, exist_ok=True)
                header = "-- @audit-support" if name == support else "-- @audit-tag shared-proof"
                file.write_text(header + "\n#guard true\n", encoding="utf-8")
            registry = root / "scripts/verification/audit_cases.json"
            registry.parent.mkdir(parents=True)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "CnLaw", "scripts"], cwd=root, check=True)
            full = runner.select_audits("shared-proof", root=root)
            self.assertEqual([a.file for a in full], [root / p for p in paths])
            self.assertEqual(runner.select_audits("", sources=paths[0], root=root), [full[0]])
            for bad in (support, "./" + paths[0], paths[0] + ";echo bad", paths[0] + "," + paths[0]):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    runner.select_audits("", sources=bad, root=root)
            with self.assertRaises(ValueError):
                runner.select_audits("shared-proof", sources=paths[0], root=root)
            registry.write_text('{"external": {"shared-proof": [{"build": ["CnLaw.Semantics.Example.Tests.Actual"]}]}}', encoding="utf-8")
            with self.assertRaises(ValueError):
                runner.select_audits("", sources=paths[0], root=root)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            subprocess.run(["git", "rm", "--cached", "-f", "--", paths[0]], cwd=root, check=True, capture_output=True)
            with self.assertRaises(ValueError):
                runner.select_audits("", sources=paths[0], root=root)

    def test_exact_registered_module_builds_original_and_requires_stock(self):
        sha = "a" * 40
        relative = "CnLaw/Semantics/Example/Tests/Actual.lean"
        audit = runner.Audit(runner.ROOT / relative, "source-proof")
        env = {"APPROVED_SEMANTIC_SHA": sha, "GITHUB_SHA": sha,
               "GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law",
               "GITHUB_EVENT_NAME": "workflow_dispatch", "REGISTERED_SEMANTIC_TAGS": "",
               "REGISTERED_SEMANTIC_SOURCES": relative, "REGISTERED_SEMANTIC_ORDINARY": "true"}
        for fail in (None, 0, 1):
            with patch.dict(os.environ, env, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
                 patch.object(runner, "select_audits", return_value=[audit]), \
                 patch.object(runner, "resolve_packages"), \
                 patch.object(runner, "build", side_effect=[RuntimeError("failed") if fail == n else None for n in range(2)]) as build, \
                 patch.object(runner, "run_audits") as run:
                if fail is None:
                    runner.main()
                else:
                    with self.assertRaisesRegex(RuntimeError, "failed"):
                        runner.main()
                self.assertEqual(build.call_count, 1 if fail == 0 else 2)
                self.assertEqual(build.call_args_list[0].args, (["CnLaw.Semantics.Example.Tests.Actual"],))
                self.assertEqual(build.call_args_list[0].kwargs, {"label": "registered-module-qualification", "maximum_threads": 1})
                if fail != 0:
                    self.assertEqual(build.call_args_list[1].kwargs, {"stock": True, "label": "registered-module-qualification"})
                run.assert_not_called()

    def test_exact_module_path_defaults_to_original_audit_and_rejects_invalid_ordinary_mode(self):
        sha = "a" * 40
        relative = "CnLaw/Semantics/Example/Tests/Actual.lean"
        audit = runner.Audit(runner.ROOT / relative, "source-proof")
        env = {"APPROVED_SEMANTIC_SHA": sha, "GITHUB_SHA": sha,
               "GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law",
               "GITHUB_EVENT_NAME": "workflow_dispatch", "REGISTERED_SEMANTIC_TAGS": "",
               "REGISTERED_SEMANTIC_SOURCES": relative}
        with patch.dict(os.environ, env, clear=True), \
             patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
             patch.object(runner, "select_audits", return_value=[audit]), \
             patch.object(runner, "resolve_packages"), patch.object(runner, "build") as build, \
             patch.object(runner, "run_audits") as run:
            runner.main()
            run.assert_called_once_with([audit], root=runner.ROOT, collect_failures=True)
            build.assert_not_called()
        for overrides, selected in (({"REGISTERED_SEMANTIC_ORDINARY": "yes"}, [audit]),
                                    ({"REGISTERED_SEMANTIC_ORDINARY": "true", "REGISTERED_SEMANTIC_TAGS": "source-proof"}, [audit]),
                                    ({"REGISTERED_SEMANTIC_ORDINARY": "true"}, [runner.Audit(audit.file, embedded=True)]),
                                    ({"REGISTERED_SEMANTIC_ORDINARY": "true"}, [audit, audit])):
            with patch.dict(os.environ, {**env, **overrides}, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=[sha+"\n", ""]), \
                 patch.object(runner, "select_audits", return_value=selected), \
                 patch.object(runner, "resolve_packages") as packages, patch.object(runner, "build") as build, \
                 patch.object(runner, "run_audits") as run, self.assertRaises(ValueError):
                runner.main()
                packages.assert_not_called()
                build.assert_not_called()
                run.assert_not_called()

    def test_untagged_embedded_article_exact_source_and_controls(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            relative = "CnLaw/Semantics/Example/001-Actual.lean"
            support = "CnLaw/Semantics/Example/Tests/Fixture.lean"
            legacy = "CnLaw/Semantics/Example/Legacy.lean"
            missing = "CnLaw/Semantics/Example/Missing.lean"
            malformed = "CnLaw/Semantics/Example/Malformed.lean"
            body = "/- CNLAW-EMBEDDED-TESTS\n#guard true\nCNLAW-END-TESTS -/\n"
            for name, content in ((relative, "formalized_article example where\n" + body),
                                  (support, "formalized_article support where\n" + body),
                                  (legacy, "def legacy := 1\n" + body),
                                  (missing, "formalized_article missing where\n"),
                                  (malformed, "formalized_article malformed where\n" + body + "def trailing := 1\n")):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "CnLaw"], cwd=root, check=True)
            selected = runner.select_audits("", sources=relative, root=root)
            self.assertEqual(selected, [runner.Audit(root / relative, embedded=True)])
            for bad in (support, legacy, missing, malformed, relative + "," + relative,
                        relative.replace("/", "\\"), "./" + relative, "../" + relative,
                        str(root / relative), relative + ";echo bad", relative + ","):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    runner.select_audits("", sources=bad, root=root)
            subprocess.run(["git", "rm", "--cached", "-f", "--", relative],
                           cwd=root, check=True, capture_output=True)
            with self.assertRaisesRegex(ValueError, "invalid selected embedded"):
                runner.select_audits("", sources=relative, root=root)

    def test_combined_limit_supports_ten_reviewed_selectors(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            tags = [f"tag-{n}" for n in range(9)]
            tagged = []
            for tag in tags:
                path = root / f"CnLaw/Semantics/Example/Tests/{tag}.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(f"-- @audit-tag {tag}\n#guard true\n", encoding="utf-8")
                tagged.append(path)
            sources = [f"CnLaw/Semantics/Example/{n:03d}-Article.lean" for n in range(13)]
            for relative in sources:
                (root / relative).write_text(
                    "formalized_article example where\n/- CNLAW-EMBEDDED-TESTS\n"
                    "#guard true\nCNLAW-END-TESTS -/\n", encoding="utf-8")
            registry = root / "scripts/verification/audit_cases.json"
            registry.parent.mkdir(parents=True)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "--", "CnLaw", "scripts"], cwd=root, check=True)
            selected = runner.select_audits(",".join(tags[:4]), sources=",".join(sources[:6]), root=root)
            self.assertEqual([audit.file for audit in selected], tagged[:4] + [root / p for p in sources[:6]])
            self.assertEqual(len(runner.select_audits(",".join(tags[:4]), sources=",".join(sources[:8]), root=root)), 12)
            for ts, ps in ((tags[:4], sources[:9]), ([], sources), (tags, [])):
                with self.assertRaisesRegex(ValueError, "invalid registered Lean audit tag selection"):
                    runner.select_audits(",".join(ts), sources=",".join(ps), root=root)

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
            select.assert_called_once_with("source-proof", sources="", root=runner.ROOT)
            packages.assert_called_once()
            run.assert_called_once_with([audit], root=runner.ROOT, collect_failures=True)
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
