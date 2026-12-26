from pathlib import Path, PurePosixPath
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
