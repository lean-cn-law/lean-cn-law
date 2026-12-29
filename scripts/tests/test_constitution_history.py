import hashlib
import json
import subprocess
import re
import unicodedata
import sys
import unittest
from pathlib import Path


HISTORY = Path(__file__).resolve().parents[2] / "corpus" / "constitution-history"


def archive_rows():
    manifest = json.loads((HISTORY.parent / "manifest.json").read_text(encoding="utf-8"))
    return [r for r in manifest["archived_texts"]
            if Path(r["local_file"]).parent.as_posix() == "corpus/constitution-history"]


class ConstitutionHistoryTests(unittest.TestCase):
    def test_history_driver_imports_numbered_modules_once(self):
        import tempfile
        from unittest.mock import patch

        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import constitution_history_audit as driver

        with tempfile.TemporaryDirectory() as directory, patch.object(driver, "ROOT", Path(directory)):
            base = driver.ROOT / "CnLaw/Semantics/Constitution"
            base.mkdir(parents=True)
            with self.assertRaises(ValueError):
                driver.render_repository()
            (base / "002-Second.lean").touch()
            (base / "001-First.lean").touch()
            (base / "Helper.lean").touch()
            imports = [s for s in driver.render_repository().splitlines() if s.startswith("import ")]
            self.assertEqual(imports, [
                "import CnLaw.Semantics.Constitution.«001-First»",
                "import CnLaw.Semantics.Constitution.«002-Second»",
                "import CnLaw.Semantics.Constitution.History",
            ])
            (base / "001-Duplicate.lean").touch()
            with self.assertRaisesRegex(ValueError, "duplicate authored article number"):
                driver.render_repository()
        for invalid in [["X", "X"], ["X\nimport Y"]]:
            with self.assertRaises(ValueError):
                driver.render(invalid)

    def test_pinned_texts(self):
        records = archive_rows()
        self.assertCountEqual((Path(row["local_file"]).name for row in records),
                              (path.name for path in HISTORY.glob("*.txt")))
        for row in records:
            with self.subTest(file=Path(row["local_file"]).name):
                digest = hashlib.sha256((HISTORY / Path(row["local_file"]).name).read_bytes()).hexdigest()
                self.assertEqual(digest, row["sha256"])

    def test_lean_version_pins_match_independent_source_files(self):
        # Edition identity is registered in Lean, but the independent text pin
        # comes from the corpus manifest, not another handwritten Version.
        root = HISTORY.parents[1]
        sys.path.insert(0, str(root / "scripts"))
        from verification.norm_verify_generation import historical_text

        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval do
  for edition in [Edition.amended2004, .amended2018] do
    let some ref := editionFamily.reference? edition | throw (IO.userError "unregistered edition")
    IO.println (ref.instrument ++ " " ++ ref.key)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=code,
                                check=True, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), 2)
        for line, year in zip(lines, (2004, 2018)):
            law, edition = line.split()
            path = HISTORY / f"edition-{year}.txt"
            row, = [r for r in archive_rows() if Path(r["local_file"]).name == path.name]
            self.assertEqual((law, edition), (row["law_id"], row["edition"]))
            raw = path.read_bytes()
            self.assertEqual(row["sha256"], hashlib.sha256(raw).hexdigest())
            self.assertEqual(historical_text(law, edition), (raw.decode("utf-8"), "fixed official text"))
            self.assertIsNone(historical_text("synthetic-other-law", edition))

    def test_version_identity_keys_match_pinned_adoption_headers(self):
        # Amendment decisions identify the resulting edition, not a reconstructed
        # full edition or an automatically inferred commencement date.
        paths = ["edition-1954.txt", "edition-1975.txt", "edition-1978.txt",
                 "amendment-1979.txt", "amendment-1980.txt", "edition-1982.txt",
                 "amendment-1988.txt", "amendment-1993.txt", "amendment-1999.txt",
                 "amendment-2004.txt", "amendment-2018.txt"]
        pins = {Path(row["local_file"]).name: row["sha256"] for row in
                archive_rows()}
        expected = []
        for name in paths:
            raw = (HISTORY / name).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), pins[name])
            header = unicodedata.normalize("NFKC", "\n".join(raw.decode("utf-8").splitlines()[:2]))
            match = re.search(r"(\d{4})年(\d{1,2})月(\d{1,2})日", header)
            self.assertIsNotNone(match, name)
            y, m, d = map(int, match.groups())
            expected.append(f"{y:04d}-{m:02d}-{d:02d}")
        root = HISTORY.parents[1]
        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval IO.println (String.intercalate "\\n" editionFamily.keys)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root,
                                input=code, check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.splitlines(), expected)

    def test_edition_replay(self):
        subprocess.run([sys.executable, "test_reconstruct.py"], cwd=HISTORY, check=True)
