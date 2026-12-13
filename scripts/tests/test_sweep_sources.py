"""Offline checks for edition and source consistency in both Z3 sweeps."""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

import admin_regs_z3_sweep as admin  # noqa: E402
import national_z3_sweep as national  # noqa: E402


class SweepSourceTests(unittest.TestCase):
    def check_cli(self, sweep, expected):
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), contextlib.redirect_stdout(diagnostics):
            status = sweep.main(["--check-committed"])
        self.assertEqual(status, expected, diagnostics.getvalue())

    def test_committed_sources(self):
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), contextlib.ExitStack() as stack:
                root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
                for name in ("OUT_JSON", "OUT_CSV", "OUT_REPORT"):
                    original = getattr(sweep, name)
                    target = root / original.name
                    target.write_bytes(original.read_bytes())
                    stack.enter_context(patch.object(sweep, name, target))
                self.check_cli(sweep, 0)
                raw = sweep.OUT_JSON.read_text(encoding="utf-8")
                with self.subTest(case="duplicate findings"):
                    changed = raw.replace('"findings": [', '"findings": [], "findings": [', 1)
                    self.assertNotEqual(raw, changed)
                    sweep.OUT_JSON.write_bytes(changed.encode())
                    self.check_cli(sweep, 1)
                for field in ("as_of", "official_url"):
                    with self.subTest(field=field):
                        payload = json.loads(raw)
                        rows = payload["findings"]
                        value = "1900-01-01" if field == "as_of" else rows[-1][field]
                        self.assertNotEqual(rows[0][field], value)
                        rows[0][field] = value
                        sweep.OUT_JSON.write_bytes(sweep.render_json_text(payload).encode())
                        sweep.OUT_CSV.write_bytes(sweep.render_csv_text(rows).encode())
                        sweep.OUT_REPORT.write_bytes(sweep.render_report_md(payload).encode())
                        self.check_cli(sweep, 1)
