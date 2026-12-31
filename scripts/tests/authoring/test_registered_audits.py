from pathlib import Path
import sys
import json
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from verification.run_registered_audits import Audit, check_audit_dependency_boundary, registered_audits, run_audits


class AuditDependencyBoundary(unittest.TestCase):
    def test_nested_audits_are_discovered_without_executing_support_modules(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            tests = root / "CnLaw/Semantics/Example/Tests"
            source = tests / "Sources/Locations.lean"
            helper = tests / "Norm/Support.lean"
            for path, header in [(source, "-- @audit-tag addresses"), (helper, "-- @audit-support")]:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(header + "\n", encoding="utf-8")
            registry = root / "scripts/verification/audit_cases.json"
            registry.parent.mkdir(parents=True)
            registry.write_text('{"embedded": []}', encoding="utf-8")
            self.assertEqual([audit.file for audit in registered_audits(root=root)], [source])
            self.assertEqual([audit.file for audit in registered_audits("addresses", root=root)], [source])
            (tests / "Unregistered.lean").touch()
            with self.assertRaisesRegex(ValueError, "Missing audit registration"):
                registered_audits(root=root)

    def test_standalone_import_builds_in_temporary_abi_not_lake_library(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            input_file = "tests/fixtures/authoring/Input.lean"
            audit_file = "tests/fixtures/authoring/Audit.lean"
            module = "tests.fixtures.authoring.Input"
            standalone = "tests/fixtures/norm-pilot/CheckedKnownReader.lean"
            registry = root / "scripts/verification/audit_cases.json"
            registry.parent.mkdir(parents=True)
            registry.write_text(json.dumps({"standalone": [
                {"file": input_file, "tag": "probe", "replay": False},
                {"file": audit_file, "tag": "probe", "replay": False},
                {"file": standalone, "tag": "checked-known-reader", "replay": False},
            ]}), encoding="utf-8")
            for rel in (input_file, audit_file, standalone, "CnLaw/Kernel/Sample.lean"):
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            def headers(_root, paths, *_args, **_kwargs):
                return [{module} if p == audit_file else {"CnLaw.Kernel.Sample"} for p in paths]
            with patch("verification.run_registered_audits._read_snapshot_headers", side_effect=headers), \
                    patch("verification.run_registered_audits.subprocess.run") as run:
                run_audits([Audit(root / audit_file)], root=root)
            commands = [call.args[0] for call in run.call_args_list]
            self.assertEqual(commands[0], ["lake", "build", "CnLaw.Kernel.Sample"])
            self.assertEqual(commands[1][:4], ["lake", "env", "lean", "-o"])
            self.assertEqual(commands[1][-1], input_file)
            self.assertTrue(commands[1][-2].replace("\\", "/").endswith(input_file.removesuffix(".lean") + ".olean"))
            self.assertEqual(commands[2], ["lake", "env", "lean", audit_file])
            self.assertEqual(run.call_args_list[1].kwargs["env"]["LEAN_PATH"],
                             run.call_args_list[2].kwargs["env"]["LEAN_PATH"])
            self.assertFalse(Path(commands[1][-2]).parent.exists())
            # The unrelated non-module path must not be parsed or built.
            # Direct selection still executes the actual registered file.
            selected = registered_audits("checked-known-reader", root=root)
            self.assertEqual([a.file for a in selected], [root / standalone])
            self.assertEqual(registered_audits("unknown-tag", root=root), [])
            with patch("verification.run_registered_audits._read_snapshot_headers", side_effect=headers), \
                    patch("verification.run_registered_audits.subprocess.run") as run:
                run_audits(selected, root=root)
            self.assertEqual([c.args[0] for c in run.call_args_list],
                             [["lake", "build", "CnLaw.Kernel.Sample"], ["lake", "env", "lean", standalone]])
            registry.write_text(json.dumps({"standalone": [
                {"file": "../invalid.lean", "tag": "checked-known-reader"},
            ]}), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "invalid test path"):
                registered_audits("checked-known-reader", root=root)
            registry.write_text('{"standalone": []}', encoding="utf-8")
            with patch("verification.run_registered_audits._read_snapshot_headers", side_effect=headers), \
                    patch("verification.run_registered_audits.subprocess.run") as run:
                with self.assertRaisesRegex(ValueError, "Unregistered standalone audit import"):
                    run_audits([Audit(root / audit_file)], root=root)
                run.assert_not_called()

    def test_transitive_audit_import_is_rejected(self):
        files = [
            "CnLaw.lean",
            "CnLaw/Semantics/Example/Query.lean",
            "CnLaw/Semantics/Example/Tests/Fixture.lean",
            "CnLawNormVerify.lean",
        ]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in files:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            audit = "CnLaw.Semantics.Example.Tests.Fixture"
            query = "CnLaw.Semantics.Example.Query"
            with patch("verification.run_registered_audits.subprocess.check_output",
                       return_value="\0".join(files) + "\0"), \
                    patch("verification.run_registered_audits.header_imports",
                          return_value=[{query}, {audit}, set(), set()]):
                with self.assertRaisesRegex(ValueError, "Production imports an audit module"):
                    check_audit_dependency_boundary(root)

            with patch("verification.run_registered_audits.subprocess.check_output",
                       return_value="\0".join(files) + "\0"), \
                    patch("verification.run_registered_audits.header_imports",
                          return_value=[{query}, set(), {query}, set()]):
                check_audit_dependency_boundary(root)


if __name__ == "__main__":
    unittest.main()
