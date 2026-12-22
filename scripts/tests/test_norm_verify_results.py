"""Run with python3 -m unittest discover -s scripts/tests -p test_norm_verify_results.py."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import norm_verify_results as pilot
from norm_verify_results import gen


class ReceiveTests(unittest.TestCase):
    def setUp(self):
        self.batch = pilot.Batch()
        self.a, self.b = self.batch.export(), self.batch.export()

    def receive(self, **kwargs):
        return self.batch.receive(self.a, self.b, **kwargs)

    def test_identity_and_self_report(self):
        for field, value in (("suffix", False), ("article", 96.0), ("paragraph", "1"),
                             ("declaration", "other"), ("edition", "2018-03-12")):
            with patch.dict(self.a["object"], {field: value}):
                self.assertEqual(self.receive()["status"], "REJECTED")
        self.assertEqual(self.batch.receive(pilot.Batch().export(), self.b)["status"], "REJECTED")
        with patch.dict(self.b, checks=[True] * 14):
            self.assertEqual(self.receive()["status"], "REJECTED")

    def test_joint_omission_and_duplicates(self):
        for packet in (self.a, self.b):
            packet["conditions"].remove("unknown-exception")
        issues = self.receive()["issues"]
        for side in ("submitted", "exported"):
            self.assertEqual(issues[side]["missing"], ["unknown-exception"])
        self.b["conditions"].append("original")
        self.a = self.batch.export()
        self.assertEqual(self.receive()["issues"], {
            "exported": {"missing": ["unknown-exception"], "extra": ["original"]}})

    def test_inventory(self):
        original = json.loads(pilot.INVENTORY.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                pilot, "INVENTORY", Path(tmp) / "inventory.json") as path:
            self.assertEqual(self.receive()["status"], "PENDING")
            for bad in (None, {}, "bad", [[]], original["required"][:-1], []):
                path.write_text(json.dumps(dict(original, required=bad)), encoding="utf-8")
                self.assertEqual(self.receive()["status"], "PENDING")
            for key, value in (("suffix", False), ("article", 96.0)):
                with patch.dict(original["object"], {key: value}):
                    path.write_text(json.dumps(original), encoding="utf-8")
                    self.assertEqual(self.receive()["status"], "PENDING")
            path.write_text("{", encoding="utf-8")
            self.assertEqual(self.receive()["status"], "PENDING")

    def test_ambiguous_source_precedes_missing_inventory(self):
        index = gen.load_national_index()
        meta, = [s for s in index if s["law_id"] == pilot.OBJECT["law"]]
        registrations = json.loads(gen.REGISTRATIONS.read_text(encoding="utf-8"))
        row, = [s for s in registrations["sources"] if s["declaration"] == pilot.SOURCE]
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                pilot, "INVENTORY", Path(tmp) / "missing"), patch.object(pilot, "_execute") as execute:
            with patch.object(gen, "load_national_index", return_value=index + [meta]):
                self.assertEqual(self.receive()["reason"], "source/version")
            with patch.object(gen, "REGISTRATIONS", Path(tmp) / "registry.json") as path:
                registrations["sources"].append(row)
                path.write_text(json.dumps(registrations), encoding="utf-8")
                duplicate = self.receive()
                self.assertEqual((duplicate["status"], duplicate["reason"]), ("ERROR", "registry"))
            self.assertEqual(self.receive()["reason"], "inventory")
            execute.assert_not_called()

    @patch.object(pilot, "_resolve", return_value=(None, "fixture"))
    def test_execution_failures(self, _):
        for values in ([True] * 13, [1] * 14, None, [True] * 15):
            with patch.object(pilot, "_execute", return_value=values):
                self.assertEqual(self.receive()["status"], "ERROR")
        with patch.object(pilot, "_execute", side_effect=subprocess.CalledProcessError(1, "lean")):
            self.assertEqual(self.receive()["status"], "ERROR")
        with patch.object(pilot, "_execute", return_value=[False] + [True] * 13):
            result = self.receive()
            self.assertEqual(result["status"], "FAIL")
            self.assertEqual(result["checks"][0], {"name": "original", "passed": False})


class LiveTests(unittest.TestCase):
    def test_lean_false_vector_and_compile_error(self):
        # Replace only the argument in the temporary Lean program, never
        # the machine values, build, discovery, receiver, or generated leaf.
        wrong = f"{pilot.REVIEW} {{{pilot.MODEL} with expected := [.aboveCounty]}} {pilot.SOURCE}"
        batch = pilot.Batch()
        with patch.object(pilot, "_CALL", wrong):
            result = batch.receive(batch.export(), batch.export())
        self.assertEqual(result["status"], "FAIL", result)
        self.assertEqual(result["checks"], [
            {"name": name, "passed": name not in ("original", "identity", "higher-level")}
            for name in pilot.POSITIONS])
        with patch.object(pilot, "_CALL", "undeclaredReview"):
            result = batch.receive(batch.export(), batch.export())
        self.assertEqual((result["status"], result["checks"]), ("ERROR", []))

    def test_four_resolver_inputs(self):
        rows = gen.scan_compiled_bindings((pilot.MODULE,))
        sources = gen.registered_sources(gen.load_registrations())
        alias = pilot.SOURCE + "Candidate"
        sources[alias] = dict(sources[pilot.SOURCE], declaration=alias)
        reviewed = json.loads(gen.REQUIRED_REGRESSIONS.read_text(encoding="utf-8"))
        remaining = [c for c in reviewed if c["function"] != pilot.REVIEW]
        self.assertEqual(len(reviewed) - len(remaining), 1)
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                gen, "scan_compiled_bindings", return_value=rows):
            fixture = Path(tmp) / "review.json"
            fixture.write_text(json.dumps(remaining), encoding="utf-8")
            for reason, change in (
                ("Norm unavailable", patch.object(gen, "norm_data_module", return_value=None)),
                ("source/version", patch.object(gen, "registered_sources", return_value=sources)),
                ("review", patch.object(gen, "REQUIRED_REGRESSIONS", fixture)),
            ):
                with change, patch.object(pilot, "_execute") as execute:
                    batch = pilot.Batch()
                    result = batch.receive(batch.export(), batch.export())
                    self.assertEqual((result["status"], result["reason"]), ("PENDING", reason))
                    self.assertEqual(result["checks"], [])
                    execute.assert_not_called()
            batch = pilot.Batch()
            with patch.object(pilot, "_execute") as execute:
                exists = Path.is_file
                for dep, reason in (("Constitution", "Norm unavailable"), ("CivilCommercial", "registry")):
                    missing = gen.ROOT / f"CnLawNational/N/{dep}/S001.lean"
                    with patch.object(Path, "is_file", lambda p: p != missing and exists(p)):
                        result = batch.receive(batch.export(), batch.export())
                        self.assertEqual((result["status"], result["reason"], result["checks"]),
                                         ("ERROR", reason, []))
                registry = json.loads(gen.REGISTRATIONS.read_text(encoding="utf-8"))
                source, = [s for s in registry["sources"] if s["declaration"] == pilot.SOURCE]
                source["items"] = source["items"].rsplit(".", 1)[0] + ".nonexistent"
                fixture.write_text(json.dumps(registry), encoding="utf-8")
                with patch.object(gen, "REGISTRATIONS", fixture):
                    for assemble in (True, False):
                        result = batch.receive(batch.export(), batch.export(), assemble_only=assemble)
                        self.assertEqual((result["status"], result["reason"], result["checks"]),
                                         ("PENDING", "source/version", []))
                result = batch.receive(batch.export(), batch.export(), assemble_only=True)
                self.assertEqual(result["status"], "ASSEMBLED")
                execute.assert_not_called()
            result = batch.receive(batch.export(), batch.export())
            self.assertEqual(result["status"], "PASS")
            self.assertEqual(len(result["checks"]), 14)
            self.assertTrue(all(c["passed"] is True for c in result["checks"]))
            self.assertEqual(len({c["name"] for c in result["checks"]}), 14)
