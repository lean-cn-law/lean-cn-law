from pathlib import Path, PurePosixPath
from types import SimpleNamespace
from unittest.mock import patch
import unittest
import tempfile

from scripts.verification.run_registered_audits import registered_embedded_audits
from scripts.verification.embedded_article_tests import (
    END, START, SEMANTICS_TEST_ROOT, discover_embedded_articles, extract_embedded_tests,
)


class EmbeddedArticleTests(unittest.TestCase):
    def test_discovery_includes_every_law_without_manual_registration(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            names = ["Constitution/1-Intro/001-New.lean", "OtherLaw/Sub/Example.lean"]
            for name in names:
                path = root / SEMANTICS_TEST_ROOT / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(f"import Init\n{START}\n#guard true\n{END}\n", encoding="utf-8")
            tagged = root / SEMANTICS_TEST_ROOT / names[1]
            tagged.write_text(f"{START}\n-- @audit-tag test-tag\n#guard true\n{END}\n", encoding="utf-8")
            (root / SEMANTICS_TEST_ROOT / "Unmarked.lean").write_text("import Init\n", encoding="utf-8")
            self.assertEqual(discover_embedded_articles(root),
                [root / SEMANTICS_TEST_ROOT / name for name in names])
            audits = registered_embedded_audits(root=root)
            self.assertEqual([(audit.file, audit.tag) for audit in audits], [(tagged, "test-tag")])
            tagged.write_text(f"{START}\n#guard true\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "expected exactly one"):
                discover_embedded_articles(root)

    def test_removing_the_entire_suite_is_not_silent(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            article = root / SEMANTICS_TEST_ROOT / "ExampleLaw" / "New.lean"
            article.parent.mkdir(parents=True)
            article.write_text("formalized_article sample where\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing its embedded test block"):
                discover_embedded_articles(root)
            article.write_text("-- formalized_article comment only\n", encoding="utf-8")
            self.assertEqual(discover_embedded_articles(root), [])
            test = article.parent / "Tests" / "Fixture.lean"
            test.parent.mkdir()
            test.write_text("formalized_article independent where\n", encoding="utf-8")
            self.assertEqual(discover_embedded_articles(root), [])

    def test_repository_marked_test_suites_are_valid(self):
        repository = Path(__file__).resolve().parents[3]
        paths = discover_embedded_articles(repository)
        self.assertTrue(paths)
        self.assertEqual(len(paths), len(set(paths)))
        self.assertTrue(all(audit.file in paths for audit in registered_embedded_audits(root=repository)))

    def test_discover_actual_imports_including_wsl_paths(self):
        from scripts.lean_module_path import project_modules_from_sources
        root = Path(__file__).resolve().parents[3]
        actual = "CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean"
        adapter = "CnLaw/Semantics/Constitution/Tests/Adapters/ConstitutionStateNature.lean"
        expected = ["CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»",
                    "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature"]
        names = "\n".join(str(root / p) for p in [actual, adapter, adapter, ".lake/External.lean"])
        self.assertEqual(project_modules_from_sources(root, names), expected)
        mount = PurePosixPath("/mnt/d/Work/lean-cn-law")
        names = "\n".join(str(mount / p) for p in [actual, adapter, ".lake/External.lean"])
        self.assertEqual(project_modules_from_sources(root, names, lean_root=mount), expected)

    def test_preserves_payload_and_line_number(self):
        contents = "def lemma := 1\n\n" + START + "\n/- nested comment -/\n#guard true\n" + END + "\n"
        self.assertEqual(extract_embedded_tests(contents), "\n\n\n/- nested comment -/\n#guard true\n")

    def test_rejects_missing_duplicate_empty_or_nonterminal_blocks(self):
        good = START + "\n#guard true\n" + END + "\n"
        for source in ("#guard true\n", good + good, START + "\n \n" + END, good + "def other := 2"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                extract_embedded_tests(source)


    def test_comment_only_is_not_a_suite(self):
        body = "-- an empty suite\n/- outer\n/- inner -/\n-/\n"
        with self.assertRaisesRegex(ValueError, "empty"):
            extract_embedded_tests(f"{START}\n{body}{END}\n")


class EmbeddedArticlePrerequisiteTests(unittest.TestCase):
    def setUp(self):
        from scripts.verification import verify
        self.verify = verify
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.articles = ["Law/001-First.lean", "Law/002-Second.lean"]
        self.sources = []
        for index, article in enumerate(self.articles):
            path = self.root / SEMANTICS_TEST_ROOT / article
            path.parent.mkdir(parents=True, exist_ok=True)
            source = f"import Init\n{START}\nimport CnLaw.Shared\n#guard {index} == {index}\n{END}\n"
            path.write_text(source, encoding="utf-8")
            self.sources.append(extract_embedded_tests(source))
        for rel in ["CnLaw/Shared.lean", "CnLaw/Extra.lean", "CnLaw/Other.lean"]:
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        for attr, value in (("ROOT", self.root), ("os", SimpleNamespace(name="posix")),
                            ("lean_cmd", lambda inner: [inner])):
            patcher = patch.object(verify, attr, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def prerequisites(self, *names):
        return "\n".join(str(self.root / ("CnLaw/" + name + ".lean")) for name in names)

    def test_native_scans_then_one_deduplicated_build_then_exact_separate_stdin(self):
        with patch.object(self.verify, "run_cmd") as run:
            run.side_effect = [self.prerequisites("Shared", "Extra", "Shared"),
                               self.prerequisites("Shared", "Other"), "", "", ""]
            self.verify.run_embedded_articles(iter(self.articles))
        self.assertEqual([(call.args[0], call.kwargs) for call in run.call_args_list], [
            (["lake env lean --src-deps --stdin"], dict(input_text=self.sources[0], display_output=False)),
            (["lake env lean --src-deps --stdin"], dict(input_text=self.sources[1], display_output=False)),
            (["lake build CnLaw.Shared CnLaw.Extra CnLaw.Other"], {}),
            (["lake env lean --stdin"], dict(input_text=self.sources[0])),
            (["lake env lean --stdin"], dict(input_text=self.sources[1])),
        ])

    def test_missing_or_failed_native_scan_stops_before_build_or_tests(self):
        for result, message in (("/external/Init.lean", "No repository imports"),
                                (self.prerequisites("Missing"), "Missing repository import"),
                                (RuntimeError("native scan failed"), "native scan failed")):
            with self.subTest(result=result), patch.object(self.verify, "run_cmd") as run:
                run.side_effect = [self.prerequisites("Shared"), result]
                with self.assertRaisesRegex(RuntimeError, message):
                    self.verify.run_embedded_articles(self.articles)
                self.assertEqual(run.call_count, 2)
                self.assertTrue(all(call.args[0] == ["lake env lean --src-deps --stdin"]
                                    for call in run.call_args_list))

    def test_single_entrypoint_and_no_tests_after_failed_shared_build(self):
        with patch.object(self.verify, "run_cmd") as run:
            self.verify.run_embedded_articles([])
            run.assert_not_called()
            run.side_effect = [self.prerequisites("Shared"), "", ""]
            self.verify.run_embedded_article(self.articles[0])
            self.assertEqual(run.call_count, 3)
            self.assertEqual(run.call_args_list[-1].kwargs, dict(input_text=self.sources[0]))
            run.reset_mock()
            run.side_effect = [self.prerequisites("Shared"), self.prerequisites("Other"),
                               RuntimeError("shared build failed")]
            with self.assertRaisesRegex(RuntimeError, "shared build failed"):
                self.verify.run_embedded_articles(self.articles)
            self.assertEqual(run.call_count, 3)
            self.assertEqual(run.call_args_list[-1].args[0], ["lake build CnLaw.Shared CnLaw.Other"])

    def test_ci_environment_resolves_again_after_build_without_coalescing_lean(self):
        import os
        from verification import run_registered_audits as runner
        events = []
        def resolve(*args, **kwargs):
            events.append("env")
            return "lean", {"LEAN_PATH": str(len(events))}
        def execute(cmd, **kwargs):
            events.append((cmd, kwargs))
            return self.prerequisites("Shared")
        with patch.object(self.verify, "os", SimpleNamespace(name="posix", environ=os.environ)), patch.dict(os.environ, CNLAW_CI_LAKE=""), \
                patch.object(self.verify.sys, "platform", "linux"), \
                patch.object(runner, "resolve_lean_environment", side_effect=resolve), \
                patch.object(self.verify, "run_cmd", side_effect=execute):
            self.verify.run_embedded_articles(self.articles, shared=True)
        self.assertEqual(events[0], "env")
        self.assertEqual(events[3], (["lake build CnLaw.Shared"], {}))
        self.assertEqual(events[4], "env")
        self.assertEqual(len(events), 7)
        for index, source in enumerate(self.sources):
            self.assertEqual(events[index + 1], (["lean", "--src-deps", "--stdin"],
                dict(input_text=source, display_output=False, env={"LEAN_PATH": "1"})))
            self.assertEqual(events[index + 5], (["lean", "--stdin"],
                dict(input_text=source, env={"LEAN_PATH": "5"})))

    def test_ci_lock_matches_the_worker_and_unknown_launchers_fall_back(self):
        import os
        from verification import run_registered_audits as runner
        launcher = self.root / "lake"
        launcher.write_bytes(Path(self.verify.__file__).with_name("ci_lake.sh").read_bytes())
        with patch.object(self.verify, "os", SimpleNamespace(name="posix", environ=os.environ)), patch.dict(os.environ, CNLAW_CI_LAKE="original"), \
                patch.object(self.verify.shutil, "which", return_value=str(launcher)), \
                patch.object(runner, "resolve_lean_environment", return_value=("lean", {})) as resolve:
            cmd, _ = self.verify._embedded_reader(["--stdin"], True)
            self.assertEqual(cmd, ["flock", "-s", str(launcher) + ".lock", "lean", "--stdin"])
            launcher.write_bytes(b"unrecognized launcher")
            self.assertEqual(self.verify._embedded_reader(["--stdin"], True),
                             (["lake env lean --stdin"], {}))
            resolve.assert_called_once()

    def test_ci_missing_environment_stops_before_scanning(self):
        import os
        from verification import run_registered_audits as runner
        with patch.object(self.verify, "os", SimpleNamespace(name="posix", environ=os.environ)), patch.dict(os.environ, CNLAW_CI_LAKE=""), \
                patch.object(self.verify.sys, "platform", "linux"), \
                patch.object(runner, "resolve_lean_environment", side_effect=ValueError("invalid")), \
                patch.object(self.verify, "run_cmd") as run:
            with self.assertRaisesRegex(ValueError, "invalid"):
                self.verify.run_embedded_articles(self.articles, shared=True)
            run.assert_not_called()
