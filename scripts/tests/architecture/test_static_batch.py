"""Source binding and publication tests. Lean exercise cases are opt-in."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import verify_static_batch as batch


def fixture(name="alpha", scope="Acme", before=""):
    return (
        "".join("import " + m + "\n" for m in batch.IMPORTS)
        + f"namespace {scope}\nopen CnLaw\n{before}formalized_article {name} retained_from .e where\n"
        + '  | S first source 1 "1"\n    | VERB "甲"\n'
        + f"end {scope}\n"
    )


class TestStaticBatch(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        self.law = self.root / batch.LAW
        self.law.mkdir(parents=True)
        self.author = self.law / "One.lean"
        self.author.write_text(fixture(), "utf8")

    def test_generated_inventory(self):
        owners = batch.catalog(self.root)
        self.assertEqual([o.qualified for o in owners], ["Acme.alpha"])
        direct, formal = batch.generate(owners)
        self.assertNotIn("One.lean", formal)
        self.assertNotIn("import " + owners[0].module, direct)
        self.assertIn("import " + owners[0].module, formal)
        self.assertIn("Lower.StaticRoster.expression", formal)
        self.assertNotIn("Lower.staticArticleTag.hasTag", formal)
        self.assertIn("Corpus.auditRegistered", formal)
        self.assertNotIn("Constitution.History", formal)

    def test_duplicate_qualified_name(self):
        (self.law / "Two.lean").write_text(fixture(), "utf8")
        with self.assertRaisesRegex(ValueError, "duplicate symbol"):
            batch.catalog(self.root)
        (self.law / "Two.lean").write_text(fixture(scope="Other"), "utf8")
        self.assertEqual(len(batch.catalog(self.root)), 2)

    def test_aliases_imports_unsupported_declarations(self):
        for body in ("import Unapproved\n", "def a := True\n", "open Foo hiding bar\n"):
            self.author.write_text(fixture(before=body), "utf8")
            with self.assertRaises(ValueError):
                batch.catalog(self.root)

    def test_formal_fallback_changes(self):
        self.author.write_text(fixture(before="def readings : CnLaw.Syntax.Static.Readings := value\n"), "utf8")
        owners = batch.catalog(self.root)
        self.assertTrue(owners[0].formal)
        self.assertIn("ArticleData.ofArticle Acme.alpha", batch.generate(owners)[0])
        self.author.write_text(fixture(), "utf8")
        stage = self.root / "trial"
        stage.mkdir()
        with self.assertRaisesRegex(ValueError, "stale staging"):
            batch.write_inputs(self.root, stage, owners, batch.generate(owners))

    def test_change_rename_add_remove(self):
        def fingerprint():
            owners = batch.catalog(self.root)
            return batch.signature(batch.generate(owners))
        first = fingerprint()
        extra = self.law / "Two.lean"
        extra.write_text(fixture(name="beta"), "utf8")
        self.assertNotEqual(first, fingerprint())
        extra.unlink()
        self.assertEqual(first, fingerprint())
        self.author.rename(self.law / "Three.lean")
        self.assertNotEqual(first, fingerprint())

    def test_environment_signature(self):
        owners = batch.catalog(self.root)
        commands = batch.generate(owners)
        table = {o.file: o.sha for o in owners}
        with patch.object(batch, "sources", return_value=table):
            base = batch.snapshot(self.root, owners, commands)
            for change in ("lean-toolchain", "lake-manifest.json", "CnLaw/Generated/Corpus/Constitution.lean", "archive", "reader"):
                table[change] = "changed"
                self.assertNotEqual(base, batch.snapshot(self.root, owners, commands))
                del table[change]

    def test_independent_corpus_data_is_in_cache_identity(self):
        with patch.object(batch, "digest", side_effect=lambda p: p.as_posix()):
            table = batch.sources(self.root)
        self.assertIn("CnLaw/Generated/Corpus/Constitution.lean", table)

    def test_no_publication_on_mismatch(self):
        (self.root / "formal.bin").write_bytes(b"canonical")
        (self.root / "0.bin").write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "formal packet differs"):
            batch.compare(self.root, 1)
        self.assertFalse((self.root / "law.bin").exists())

    def test_protected_geometry_baseline(self):
        stage = self.root / "trial"
        stage.mkdir()
        (stage / "0.bin").write_bytes(b"trusted canonical data")
        import hashlib
        wire = hashlib.sha256(b"trusted canonical data").hexdigest()
        target = batch.publish(stage, self.root, "a" * 64, wire, 1, "archive-A")
        trusted = batch.digest(target / "receipt.json")
        self.assertEqual(batch.baseline_bytes(target, trusted, "archive-A"), b"trusted canonical data")
        self.assertIsNone(batch.baseline_bytes(target, trusted, "archive-B"))
        with self.assertRaisesRegex(ValueError, "untrusted baseline receipt"):
            batch.baseline_bytes(target, "0" * 64, "archive-A")
        (target / "law.bin").write_bytes(b"other packet")
        with self.assertRaisesRegex(ValueError, "untrusted baseline packet"):
            batch.baseline_bytes(target, trusted, "archive-A")

    def test_geometry_gate_only_calls_real_runner_for_matching_archive(self):
        stage = self.root / "trial"
        stage.mkdir()
        with patch.object(batch, "baseline_bytes", return_value=None), patch.object(batch, "run_lean") as run:
            batch.geometry_gate(stage, self.root, "a" * 64, "archive-A")
            run.assert_not_called()
        with patch.object(batch, "baseline_bytes", return_value=b"base"), patch.object(batch, "run_lean") as run:
            batch.geometry_gate(stage, self.root, "a" * 64, "archive-A")
            self.assertEqual(run.call_count, 2)
            self.assertEqual((stage / "baseline.bin").read_bytes(), b"base")
            self.assertIn("GeometryPublication.compare", (stage / "Geometry.lean").read_text("utf8"))
            self.assertIn(str(stage / "formal.bin"), run.call_args.args[0])

    def test_atomic_publication_rejects_stale_result(self):
        def publish(i):
            stage = self.root / f"trial{i}"
            stage.mkdir()
            for file in ("formal.bin", "0.bin"):
                (stage / file).write_bytes(b"canonical")
            return batch.publish(stage, self.root, "key", batch.compare(stage, 1), 1)
        target = publish(0)
        self.assertEqual(publish(1), target)
        manifest = target / "receipt.json"
        record = json.loads(manifest.read_text("utf8"))
        manifest.write_text("{}", "utf8")
        with self.assertRaisesRegex(ValueError, "stale receipt"):
            publish(2)
        manifest.write_text(json.dumps(record), "utf8")
        (target / "law.bin").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "stale artifact"):
            publish(3)


if __name__ == "__main__":
    unittest.main()
