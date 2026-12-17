"""Offline checks for the Verify timing report."""
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reporting import ci_run_timing as timing  # noqa: E402


def at(clock):
    return "2026-12-17T" + clock + "Z"


class TimingTests(unittest.TestCase):
    def test_real_verify_gaps_and_independent_national_job(self):
        for end, start, gap in [("01:52:29", "03:38:10", 6341),
                                ("02:20:38", "04:34:06", 8008),
                                ("23:27:10", "23:27:27", 17)]:
            def job(name, begin, finish):
                return dict(id=name, name=name, created_at=at(begin), started_at=at(begin),
                            completed_at=at(finish), steps=[], cache=[])

            run = dict(id=1, event="push", conclusion="success",
                       created_at=at("00:00:00"), updated_at=at("23:59:59"),
                       jobs=[job("verify-core", "00:00:00", end),
                             job("verify-national", "00:00:00", "23:59:59"),
                             job("verify", start, "23:59:59")])
            self.assertIn(f"Pre-verify gap P50 / P95: {gap} / {gap}", timing.report([run]))
            with self.assertRaises(ValueError):
                timing.report([run, run])
            run["jobs"].append(dict(run["jobs"][0]))
            with self.assertRaisesRegex(ValueError, "duplicate job IDs"):
                timing.report([run])

    def test_unknown_durations_do_not_become_zero(self):
        self.assertIsNone(timing.seconds(None, at("00:00:00")))
        self.assertIsNone(timing.seconds(at("01:00:00"), at("00:00:00")))
        self.assertEqual(timing.percentile([None, 0, 5, 6, 9], 50), 5)
        self.assertEqual(timing.percentile([None, 0, 5, 6, 9], 95), 9)
        self.assertEqual(timing.percentile([], 95), "—")

    def test_cache_restore_needs_positive_evidence(self):
        for marker, expected in [
            ("Cache restored from key: lake-new", "exact"),
            ("Cache restored from key: lake-old", "partial"),
            ("Cache not found for input keys: lake-new", "miss"),
            ("Cache hit for: lake-new", "unknown"),
            ("Cache restored from key: ***", "unknown"),
        ]:
            log = ("t ##[group]Run actions/cache/restore@v5\n"
                   "t   key: lake-new\n"
                   f"t {marker}\nt ##[group]Run echo\nt Cache restored from key: lake-new")
            self.assertEqual(timing.cache_results(log), [expected])

    def test_expired_logs_skip_and_missing_jobs(self):
        run = dict(id=123, path=timing.WORKFLOW, status="completed", run_attempt=1,
                   event="push", conclusion="cancelled", created_at=at("00:00:00"),
                   updated_at=at("00:01:00"))
        job = dict(id=9, name="verify-core", conclusion="cancelled",
                   created_at=at("00:00:00"), started_at=None, completed_at=None,
                   steps=[dict(name="Cache Lake build artifacts", conclusion="success")])
        pages = [dict(total_count=2, jobs=[job]), dict(jobs=[dict(id=10, conclusion="skipped")])]
        with patch.object(timing, "api", side_effect=[json.dumps(run), json.dumps(pages),
                                                     subprocess.CalledProcessError(1, "gh")]):
            snap = timing.collect(123, True)
        self.assertEqual(len(snap["jobs"]), 1)
        self.assertIn("unknown=1", timing.report([snap]))
        pages.pop()
        with patch.object(timing, "api", side_effect=[json.dumps(run), json.dumps(pages)]):
            with self.assertRaises(ValueError):
                timing.collect(123, False)

    def test_unrelated_or_rerun_is_rejected(self):
        for change in (dict(path="other"), dict(run_attempt=2), dict(status="queued")):
            run = dict(path=timing.WORKFLOW, status="completed", run_attempt=1) | change
            with patch.object(timing, "api", return_value=json.dumps(run)):
                with self.assertRaises(ValueError):
                    timing.collect(1, False)
