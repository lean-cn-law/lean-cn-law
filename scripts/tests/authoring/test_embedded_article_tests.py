from pathlib import Path, PurePosixPath
import unittest

from scripts.verification.embedded_article_inventory import (
    ARTICLE_TESTS, SEMANTICS_TEST_ROOT,
)
from scripts.verification.run_registered_audits import registered_embedded_audits
from scripts.verification.embedded_article_tests import END, START, extract_embedded_tests


class EmbeddedArticleTests(unittest.TestCase):
    def test_registered_tests_cover_all_marked_files_once(self):
        repository = Path(__file__).resolve().parents[3]
        root = repository / SEMANTICS_TEST_ROOT
        marked = []
        for article in root.rglob("*.lean"):
            source = article.read_text(encoding="utf-8")
            lines = source.splitlines()
            if START in lines or END in lines:
                extract_embedded_tests(source)
                marked.append(article.relative_to(root).as_posix())
        scoped = [audit.file.relative_to(root).as_posix()
                  for audit in registered_embedded_audits(root=repository)
                  if audit.file.is_relative_to(root)]
        self.assertCountEqual([*ARTICLE_TESTS, *scoped], marked)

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
