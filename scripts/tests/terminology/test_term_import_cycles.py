"""Pre-build term dependency checks must fail closed and report full cycles."""
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))

import author_preflight
from check_term_import_cycles import (
    PreviewBuffer, check_edges, insert_imports, pinned_owners, production_term_sources,
    proposed_imports,
)


class TermImportCycleTests(unittest.TestCase):
    def test_production_index_check_does_not_resolve_test_only_terms(self):
        source = "CnLaw/Semantics/Example/Production.lean"
        fixture = "CnLaw/Semantics/Example/Tests/Syntax/Fixture.lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            for relative, reference in ((source, "Main.publicTerm"), (fixture, "Mock.localTerm")):
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(f"use_term {reference} => model\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            selected = production_term_sources(root)
            self.assertEqual(selected, {source})
            for relative in selected:
                self.assertEqual(proposed_imports(
                    (root / relative).read_text(encoding="utf-8"),
                    {"Main.publicTerm": "CnLaw.First"},
                ), {"CnLaw.First"})

    def test_same_file_and_already_available_are_not_added(self):
        graph = {"Chap.Earlier": set(), "Chap.Later": {"Chap.Earlier"}}
        self.assertEqual(check_edges(graph, {"Chap.Later": {"Chap.Later", "Chap.Earlier"}}), {})
        self.assertEqual(check_edges({"A": set(), "B": set()}, {"B": {"A"}}), {"B": ["A"]})

    def test_import_already_loaded_through_a_real_bridge(self):
        existing = {"A": {"Bridge"}, "Bridge": {"B"}, "B": set()}
        self.assertEqual(check_edges(existing, {"A": {"B"}}), {})

    def test_author_preflight_rejects_references_before_build_without_locked_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = "CnLaw/Semantics/Consumer.lean"
            file = root / path
            file.parent.mkdir(parents=True)
            with patch.object(author_preflight, "ROOT", root):
                file.write_text('-- use_term noReference\n', encoding="utf-8")
                author_preflight.check_term_dependencies({path}, None, None)
                file.write_text('use_term Source.term => node\n', encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "Term references require"):
                    author_preflight.check_term_dependencies({path}, None, None)

    def test_insertion_preserves_comments_and_crlf(self):
        old = "/- Fake line\r\nimport Nope\r\n-/\r\nimport Init\r\ndef n := 1\r\n"
        expected = old.replace("import Init", "import CnLaw.«1-Chapter».«001-Source»\r\nimport Init")
        self.assertEqual(insert_imports(old, ["CnLaw.«1-Chapter».«001-Source»"]), expected)
        self.assertEqual(insert_imports("-- import Init\ndef n := 1\n", ["CnLaw.Dep"]),
                         "-- import Init\nimport CnLaw.Dep\ndef n := 1\n")
        self.assertEqual(insert_imports("module\nprelude\n\ndef n := 1\n", ["CnLaw.Dep"]),
                         "module\nprelude\n\nimport CnLaw.Dep\ndef n := 1\n")

    def test_overlay_positions_do_not_hide_import_errors(self):
        overlay = PreviewBuffer("-- comment\nimport A\nimport B\ndef value := 0\n", 1, 2)
        self.assertEqual([overlay.source_line(i) for i in range(4)], [0, None, None, 1])
        self.assertEqual([overlay.lean_line(i) for i in range(2)], [0, 3])

    def test_indirect_and_simultaneously_proposed_cycles(self):
        with self.assertRaisesRegex(ValueError, "A → B → C → A"):
            check_edges({"A": set(), "B": {"C"}, "C": {"A"}}, {"A": {"B"}})
        with self.assertRaisesRegex(ValueError, "A → B → A"):
            check_edges({"A": set(), "B": set()}, {"A": {"B"}, "B": {"A"}})

    def test_missing_indexed_owner_is_not_silently_ignored(self):
        with self.assertRaisesRegex(ValueError, "Indexed module no longer exists"):
            check_edges({"A": set()}, {"A": {"OldPlace"}})

    def test_reads_citations_not_comment_or_string(self):
        owners = {"CnLaw.First.origin": "CnLaw.First", "CnLaw.Other.origin": "CnLaw.Other"}
        source = '-- use_term notAReference\ndef text := "use_term notAReference"\nuse_term First.origin => result'
        self.assertEqual(proposed_imports(source, owners), {"CnLaw.First"})
        with self.assertRaisesRegex(ValueError, "qualify"):
            proposed_imports("use_term origin => result", owners)

    def test_adjacent_parentheses_cannot_hide_cycles(self):
        owners = {"First.term": "First"}
        for ref in (" (First.term)", "(First.term)", "((First.term))", "(( _root_.First.term ))"):
            with self.subTest(ref=ref), self.assertRaisesRegex(ValueError, "Second → First → Second"):
                imports = proposed_imports("use_term" + ref, owners)
                check_edges({"First": {"Second"}, "Second": set()}, {"Second": imports})
        for decoy in ("use_termExtra(First.term)", "use_term'(First.term)", "A.use_term(First.term)",
                      '-- use_term(First.term)', '"use_term(First.term)"', '/- use_term(First.term) -/'):
            self.assertEqual(proposed_imports(decoy, owners), set())

    def test_parentheses_and_root_qualification_do_not_hide_references(self):
        owners = {"CnLaw.First.origin": "CnLaw.First"}
        for ref in ("(First.origin)", "(( First.origin ))", "_root_.CnLaw.First.origin",
                    "( _root_.CnLaw.First.origin )"):
            with self.subTest(ref=ref):
                self.assertEqual(proposed_imports(f"use_term {ref} => result", owners),
                                 {"CnLaw.First"})

        with self.assertRaisesRegex(ValueError, "no reusable"):
            proposed_imports("use_term _root_.First.origin => result", owners)

    def test_rejects_wrong_revision_dirty_and_partial_indexes(self):
        sha = "a" * 40
        sample = {"commit": sha, "dirty": False, "modules": ["CnLaw"],
                  "lexicalDefinitions": [], "fieldReferences": [], "nodeCompetitionProofs": [], "entries": [
            {"id": "CnLaw.First.origin", "reuse": {"import": "import CnLaw.«1-Chapter».«001-First»"}},
            {"id": "CnLaw.ExplanationOnly"},
        ]}
        self.assertEqual(pinned_owners(sample, sha),
                         {"CnLaw.First.origin": "CnLaw.«1-Chapter».«001-First»"})
        with self.assertRaisesRegex(ValueError, "lexicalDefinitions"):
            pinned_owners({**sample, "lexicalDefinitions": None}, sha)
        for changes in ({"commit": "b" * 40}, {"dirty": True}, {"modules": ["CnLaw.First"]}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                pinned_owners({**sample, **changes}, sha)


if __name__ == "__main__":
    unittest.main()
