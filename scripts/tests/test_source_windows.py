import sys
from pathlib import Path
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source_windows import Observation, active_at, active_at_start
from query_terminology import legal_observation, source_status, definition_history


class SourceWindowTests(unittest.TestCase):
    basis = "UTC+08 synthetic seconds"
    day = 20260102

    def boundary(self, tick, precision):
        return dict(day=self.day, tick=tick, precision=precision)

    def test_intraday_source_and_missing_clock(self):
        morning = dict(timeBasis=self.basis, **{"from": self.boundary(32400, "hour"),
                                                "until": self.boundary(55800, "minute")})
        afternoon = dict(timeBasis=self.basis, **{"from": self.boundary(55800, "minute"),
                                                  "until": 20260103})
        self.assertIsNone(active_at(morning, self.day))
        self.assertIsNone(active_at(afternoon, self.day))
        self.assertTrue(active_at(morning, Observation(self.day, 32400, self.basis)))
        self.assertFalse(active_at(morning, Observation(self.day, 55800, self.basis)))
        self.assertTrue(active_at(afternoon, Observation(self.day, 55800, self.basis)))
        self.assertIsNone(active_at(afternoon, Observation(self.day, 55800, "foreign clock")))
        row = dict(recordedWindows=[dict(edition="morning", window=morning),
                                    dict(edition="afternoon", window=afternoon)])
        self.assertEqual(source_status(row, self.day), "unknown")
        self.assertEqual(source_status(row, Observation(self.day, 55800, self.basis)), "recorded-in-force")
        entry = {**row, "source": "fixture:morning:1:1"}
        self.assertEqual(definition_history(entry, self.day, None)["selectionStatus"], "unknown")
        self.assertEqual(definition_history(entry, Observation(self.day, 55800, self.basis), None)
                         ["selectedDefinition"]["edition"], "afternoon")
        self.assertTrue(active_at_start(afternoon, afternoon))
        self.assertFalse(active_at_start(morning, afternoon))
        foreign = {**afternoon, "timeBasis": "foreign clock"}
        self.assertIsNone(active_at_start(afternoon, foreign))

    def test_validity_and_explicit_basis(self):
        malformed = {"from": self.boundary(1, "second"), "until": None}
        self.assertIsNone(active_at(malformed, self.day))
        zero = {"timeBasis": self.basis, "from": self.boundary(1, "hour"),
                "until": self.boundary(1, "second")}
        self.assertIsNone(active_at(zero, Observation(self.day, 1, self.basis)))
        legacy = {"from": 20260101, "until": 20260103}
        self.assertTrue(active_at(legacy, self.day))
        self.assertFalse(active_at(legacy, 20260103))
        self.assertEqual(legal_observation("2026-01-02", 55800, self.basis),
                         Observation(self.day, 55800, self.basis))
        for args in [("2026-01-02", 55800, None), (None, 55800, self.basis),
                     ("2026-01-02", -1, self.basis)]:
            with self.assertRaises(ValueError):
                legal_observation(*args)
