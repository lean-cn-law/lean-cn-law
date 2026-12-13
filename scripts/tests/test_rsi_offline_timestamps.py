"""Regression tests for the RSI offline snapshot merge window."""

from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import repo_rsi_digest as rsi  # noqa: E402


class OfflineTimestampTests(unittest.TestCase):
    def test_bad_snapshot_values_fail_with_field_and_value(self):
        bad_values = (
            "not-a-time", "2026-12-12T02:00:00", "2026-12-12", "",
            "2026-02-29T02:00:00Z", "2026-12-12T24:00:00Z",
            "20261212T020000+0530", "2026-12-12X02:00:00Z",
            "2026-12-12T02:00:00,125Z", "2026-12-12T02:00:00.1234567Z",
            0, False, [], {}, "0001-01-01T00:00:00+01:00",
            "2026-12-12T02:00:00+00:99", "2026-12-12T02:00:00-0060",
            "2026-12-12T02:00:00+00:00:60", "2026-12-12T02:00:00-000099.5",
            "2026-12-12T02:00:00+24:00", "2026-12-12T02:00:00-00:00:00.5",
            "2026-12-12T02:00:00+05:30:00", "2026-12-12T02:00:00+053000",
            "2026-12-12T02:00:00+05:30.5",
        )
        for value in bad_values:
            for field, update in (
                ("generated_at", {"generated_at": value}),
                ("merged_prs[1].merged_at", {"merged_prs": [{}, {"merged_at": value}]}),
            ):
                with self.subTest(field=field, value=value):
                    snapshot = {"generated_at": "2026-12-12T06:00:00Z", **update}
                    with self.assertRaises(ValueError) as raised:
                        rsi.compute_rsi_metrics(snapshot)
                    self.assertIn(field, str(raised.exception))
                    self.assertIn(repr(value), str(raised.exception))

    def test_valid_iso_offset_forms(self):
        for stamp, expected_utc in (
            ("2026-12-12T02:00:00Z", "2026-12-12T02:00:00Z"),
            ("2026-12-12T02:00:00+05", "2026-12-11T21:00:00Z"),
            ("2026-12-12T02:00:00+0530", "2026-12-11T20:30:00Z"),
            ("2026-12-12T02:00:00-23:59", "2026-12-13T01:59:00Z"),
            ("2026-12-12T02:00:00+23:59", "2026-12-11T02:01:00Z"),
        ):
            with self.subTest(stamp=stamp):
                metrics = rsi.compute_rsi_metrics(
                    {"generated_at": stamp, "merged_prs": [{"merged_at": stamp}]}
                )
                self.assertEqual(metrics.generated_at, expected_utc)
                self.assertEqual(metrics.merged_prs_window, 1)

    def test_fractional_seconds_with_space_and_compact_offset(self):
        for digits in range(1, 7):
            fraction = "123456"[:digits]
            with self.subTest(fraction=fraction):
                snapshot = {
                    "generated_at": f"2026-12-12 02:00:00.{fraction}+0530",
                    "merged_prs": [
                        {"author": "upper", "merged_at": "2026-12-11T20:30:00Z"},
                        {"author": "after", "merged_at": f"2026-12-11 20:30:00.{fraction}Z"},
                    ],
                }
                metrics = rsi.compute_rsi_metrics(snapshot)
                self.assertEqual(metrics.generated_at, "2026-12-11T20:30:00Z")
                self.assertEqual(metrics.merged_prs_window, 1)
                self.assertEqual(metrics.merged_pr_authors, ["upper"])

    def test_missing_and_null_generated_at_use_the_clock(self):
        now = datetime(2026, 12, 12, 6, 0, tzinfo=timezone.utc)
        with patch.object(rsi, "datetime", wraps=datetime) as clock:
            clock.now.return_value = now
            for snapshot in ({}, {"generated_at": None}):
                with self.subTest(snapshot=snapshot):
                    metrics = rsi.compute_rsi_metrics(snapshot)
                    self.assertEqual(metrics.generated_at, "2026-12-12T06:00:00Z")

    def test_inclusive_utc_window_with_offsets_and_legacy_rows(self):
        snapshot = {
            "generated_at": "2026-12-12T02:00:00.900000+05:30",
            "merged_prs": [
                {"author": "before", "merged_at": "2026-12-10T20:29:59.999999Z"},
                {"author": "lower", "merged_at": "2026-12-10T15:30:00-05:00"},
                {"author": "upper", "merged_at": "2026-12-11T20:30:00+00:00"},
                {"author": "after", "merged_at": "2026-12-12T02:00:00.000001+05:30"},
                {"author": "missing"},
                {"author": "null", "merged_at": None},
            ],
        }
        metrics = rsi.compute_rsi_metrics(snapshot)
        self.assertEqual(metrics.generated_at, "2026-12-11T20:30:00Z")
        self.assertEqual(metrics.merged_prs_window, 4)
        self.assertEqual(metrics.merged_pr_authors, ["lower", "missing", "null", "upper"])

    def test_explicit_now_overrides_snapshot_and_is_normalized(self):
        snapshot = {"generated_at": "2026-12-13T06:00:00Z"}
        now = datetime(2026, 12, 12, 2, tzinfo=timezone(timedelta(hours=8)))
        metrics = rsi.compute_rsi_metrics(snapshot, now=now)
        self.assertEqual(metrics.generated_at, "2026-12-11T18:00:00Z")
        with self.assertRaisesRegex(ValueError, "now:.*timezone"):
            rsi.compute_rsi_metrics(snapshot, now=now.replace(tzinfo=None))

    def test_out_of_range_window_has_a_diagnostic(self):
        snapshot = {"generated_at": "0001-01-01T00:00:00Z"}
        with self.assertRaisesRegex(ValueError, "Merge window is out of range"):
            rsi.compute_rsi_metrics(snapshot)

    def test_cli_rejects_bad_timestamps_before_writing_reports(self):
        with TemporaryDirectory() as tmp:
            snapshot_path = Path(tmp) / "snapshot.json"
            report_path = Path(tmp) / "digest.md"
            metrics_path = Path(tmp) / "metrics.json"
            for field, update, value in (
                ("generated_at", {"generated_at": "not-a-time"}, "not-a-time"),
                ("merged_prs[0].merged_at", {"merged_prs": [{"merged_at": "not-a-time"}]}, "not-a-time"),
                (
                    "merged_prs[0].merged_at",
                    {"merged_prs": [{"merged_at": "2026-12-12T02:00:00"}]},
                    "2026-12-12T02:00:00",
                ),
                (
                    "generated_at",
                    {
                        "generated_at": "2026-12-12T02:00:00+00:99",
                        "merged_prs": [{"author": "sample", "merged_at": "2026-12-12T01:00:00Z"}],
                    },
                    "2026-12-12T02:00:00+00:99",
                ),
                (
                    "merged_prs[0].merged_at",
                    {
                        "generated_at": "2026-12-12T02:00:00Z",
                        "merged_prs": [{"merged_at": "2026-12-12T02:00:00-00:00:00.5"}],
                    },
                    "2026-12-12T02:00:00-00:00:00.5",
                ),
            ):
                with self.subTest(field=field, value=value):
                    snapshot = {"generated_at": "2026-12-12T06:00:00Z", **update}
                    snapshot_path.write_text(json.dumps(snapshot), encoding="utf-8")
                    result = subprocess.run(
                        [sys.executable, str(SCRIPTS / "repo_rsi_digest.py"),
                         "--input-json", str(snapshot_path), "--output", str(report_path),
                         "--json-out", str(metrics_path)],
                        capture_output=True, text=True, check=False,
                    )
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(field, result.stderr)
                    self.assertIn(repr(value), result.stderr)
                    self.assertIn("whole-minute UTC offset", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(result.stdout, "")
                    self.assertFalse(report_path.exists())
                    self.assertFalse(metrics_path.exists())
