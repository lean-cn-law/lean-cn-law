"""Regression for numbered chapter/article modules in generators and audits."""
from pathlib import Path, PurePosixPath
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from author_preflight import check_scope
from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from sync_registry import render_cnlaw_root
from verification import verify
from verification.norm_verify_scope import LeanObject


class NumberedModuleTests(unittest.TestCase):
    def test_real_constitution_modules_round_trip(self):
        chapter = Path("CnLaw/Semantics/Constitution/1-GeneralPrinciples")
        names = ["001-StateNature", "002-PopularSovereignty", "003-StateOrganization"]
        files = [chapter / (name + ".lean") for name in names]
        wanted = [f"CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«{name}»" for name in names]
        self.assertEqual(check_scope({f.as_posix() for f in files}), (wanted, []))
        imports = render_cnlaw_root(ROOT).splitlines()
        with patch.object(verify, "ROOT", ROOT):
            modules = verify.project_lean_modules()
        for path, module in zip(files, wanted):
            self.assertTrue((ROOT / path).is_file())
            self.assertEqual(module_name_for_path(PurePosixPath(path)), module)
            self.assertEqual(source_path_for_module(module), path)
            self.assertEqual(LeanObject(path.as_posix(), "cnlaw", False).module, module)
            self.assertIn(f"import {module}", imports)
            self.assertIn(module, modules)

    def test_noncanonical_and_instruction_like_paths_remain_rejected(self):
        for module in (
            "CnLaw.1-GeneralPrinciples.001-StateNature",
            "CnLaw.«../Foo»",
            "CnLaw.«001-Test»\n#eval true",
            "CnLaw.«001.A»",
            "CnLaw.«Foo»",
        ):
            with self.subTest(module=module):
                self.assertFalse(valid_module_name(module))
                with self.assertRaises(ValueError):
                    source_path_for_module(module)
        with self.assertRaises(ValueError):
            module_name_for_path(PurePosixPath("CnLaw/bad-name.lean"))
        self.assertEqual(source_path_for_module("CnLaw.Plain"), PurePosixPath("CnLaw/Plain.lean"))


if __name__ == "__main__":
    unittest.main()
