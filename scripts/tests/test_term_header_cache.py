import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_term_import_cycles import HeaderCache, check_edges


class HeaderCacheTests(unittest.TestCase):
    def test_changes_in_live_buffer_and_saved_provider_recheck_cycle(self):
        def parse(root, names):
            calls.append(names)
            return [
                {row.split()[1] for row in (root / name).read_text().splitlines()
                 if row.startswith("import ")}
                for name in names
            ]

        with tempfile.TemporaryDirectory() as temp, patch(
                "check_term_import_cycles.header_imports", side_effect=parse):
            root = Path(temp)
            paths = ["A.lean", "B.lean", "C.lean"]
            calls = []
            for name in paths:
                (root / name).write_text("")
            (root / "lean-toolchain").write_text("old")
            cache = HeaderCache()
            cache.read(root, paths, {"A.lean": "def x := 1"})
            self.assertEqual(len(calls[-1]), 3)
            cache.read(root, paths, {"A.lean": "def x := 2"})
            self.assertEqual(len(calls[-1]), 1)
            cache.read(root, paths, {"A.lean": "def x := 2"})
            self.assertEqual(len(calls), 2)
            provider = root / "B.lean"
            before = provider.stat()
            provider.write_text("import A\n")
            os.utime(provider, ns=(before.st_atime_ns, before.st_mtime_ns))
            imports = cache.read(root, paths, {"A.lean": "def x := 2"})
            self.assertEqual(calls[-1], ["B.lean"])
            with self.assertRaisesRegex(ValueError, "A → B → A"):
                check_edges(dict(zip(("A", "B", "C"), imports)), {"A": {"B"}})
            (root / "lean-toolchain").write_text("new")
            cache.read(root, paths, {"A.lean": "def x := 2"})
            self.assertEqual(len(calls[-1]), 3)
