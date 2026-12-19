from pathlib import Path
import unittest

from scripts.verification.embedded_article_inventory import ARTICLE_TESTS, EMBEDDED_TEST_DEPENDENCIES
from scripts.verification.embedded_article_tests import END, START, extract_embedded_tests


class EmbeddedArticleTests(unittest.TestCase):
    def test_registered_tests_cover_all_marked_constitution_files_once(self):
        root = Path(__file__).resolve().parents[2] / "CnLaw/Semantics/Constitution"
        marked = []
        for article in root.rglob("*.lean"):
            source = article.read_text(encoding="utf-8")
            lines = source.splitlines()
            if START in lines or END in lines:
                extract_embedded_tests(source)
                marked.append(article.relative_to(root).as_posix())
        self.assertCountEqual(ARTICLE_TESTS, marked)
        self.assertFalse(EMBEDDED_TEST_DEPENDENCIES.keys() - set(marked))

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
