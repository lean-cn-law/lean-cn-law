from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from verification.run_registered_audits import check_audit_dependency_boundary, registered_audits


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
