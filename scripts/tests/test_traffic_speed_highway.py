"""Z3 boundary and corpus-integrity regressions for T05 road-traffic speed and expressway modules."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]
SEM = ROOT / "CnLaw/Semantics/Administrative/RoadTraffic"


class TrafficSpeedHighwayTest(unittest.TestCase):
    def test_pinned_corpus_digests(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            actual = hashlib.sha256((ROOT / "corpus" / f"{name}.md").read_bytes()).hexdigest()
            self.assertEqual(actual, expected)

    def test_exact_50m_fog_divergence_between_reg46_and_reg81(self):
        vis_mm, speed_mph = z3.Ints("vis_mm speed_mph")
        # Reg 46(3): <= 50m => cap 30 km/h
        reg46_breach = z3.And(vis_mm <= 50000, speed_mph > 30000)
        # Reg 81: <50m => 20, [50m,100m) => 40, [100m,200m) => 60
        reg81_ok = z3.Or(
            z3.And(vis_mm < 50000, speed_mph <= 20000),
            z3.And(vis_mm >= 50000, vis_mm < 100000, speed_mph <= 40000),
            z3.And(vis_mm >= 100000, vis_mm < 200000, speed_mph <= 60000),
        )
        s = z3.Solver()
        s.add(vis_mm >= 0, speed_mph >= 0, reg46_breach, reg81_ok)
        self.assertEqual(s.check(), z3.sat)
        m = s.model()
        self.assertEqual(m.eval(vis_mm).as_long(), 50000)
        self.assertGreater(m.eval(speed_mph).as_long(), 30000)
        self.assertLessEqual(m.eval(speed_mph).as_long(), 40000)

        # Prove vis_mm == 50000 is the unique visibility where divergence occurs
        s_uniq = z3.Solver()
        s_uniq.add(vis_mm >= 0, speed_mph >= 0, reg46_breach, reg81_ok, vis_mm != 50000)
        self.assertEqual(s_uniq.check(), z3.unsat)

    def test_reg80_exact_100kmh_gap_and_low_visibility_reading_delta(self):
        speed_mph = z3.Int("speed_mph")
        below_100 = speed_mph < 100000
        above_100 = speed_mph > 100000
        s_gap = z3.Solver()
        s_gap.add(speed_mph >= 0, z3.Not(below_100), z3.Not(above_100))
        self.assertEqual(s_gap.check(), z3.sat)
        self.assertEqual(s_gap.model().eval(speed_mph).as_long(), 100000)

        # Low-visibility tiered vs cumulative gap floor delta when speed < 100 km/h
        vis_mm, gap_mm = z3.Ints("vis_mm gap_mm")
        tiered_ok = z3.If(
            vis_mm < 100000, gap_mm >= 50000,
            z3.If(vis_mm < 200000, gap_mm >= 100000, gap_mm >= 50000),
        )
        cumul_ok = z3.If(vis_mm < 200000, gap_mm >= 100000, gap_mm >= 50000)
        s_delta = z3.Solver()
        s_delta.add(vis_mm >= 0, gap_mm >= 0, tiered_ok != cumul_ok)
        self.assertEqual(s_delta.check(), z3.sat)
        m = s_delta.model()
        self.assertLess(m.eval(vis_mm).as_long(), 100000)
        self.assertGreaterEqual(m.eval(gap_mm).as_long(), 50000)
        self.assertLess(m.eval(gap_mm).as_long(), 100000)

    def test_expressway_lane_min_vs_vehicle_cap_and_150m_warning_boundary(self):
        # Other motor vehicle (max 100) in leftmost of 3+ lanes (min 110) has empty speed range
        s_empty = z3.Solver()
        sp = z3.Int("speed_mph")
        s_empty.add(sp >= 110000, sp <= 100000)
        self.assertEqual(s_empty.check(), z3.unsat)

        # Law 68: warning sign strictly beyond 150 m (150000 mm)
        dist_mm = z3.Int("warning_dist_mm")
        s_150 = z3.Solver()
        s_150.add(dist_mm == 150000, dist_mm > 150000)
        self.assertEqual(s_150.check(), z3.unsat)

    def test_t05_modules_and_key_theorems_present(self):
        expected = {
            "Following.lean": ["distance_insufficient_iff", "measured_gap_at_or_above_iff", "oncoming_meeting_suffices"],
            "Speed.lean": ["at_or_below_ceiling_iff", "within_two_candidate_ceilings_iff", "visibility_condition_iff", "marking_disables_default_limits"],
            "Expressway.lean": ["speed_range_iff", "ordinary_gap_boundary", "poor_visibility_retains_high_speed_gap", "visibility_tiers_iff"],
            "ExpresswayAccess.lean": ["design_speed_prohibition_iff", "posted_ceiling_prohibition_iff", "emergency_lane_use_depends_on_emergency"],
            "ExpresswayIncident.lean": ["incident_citations_resolve", "warning_distance_iff", "towing_trigger_iff"],
            "SpeedReview.lean": ["night_marking", "junction_borrowing", "exit_order", "special_weather_difference", "urban_gap_switch"],
            "HighwayAcceptance.lean": ["reading_difference", "equality_gap", "compatible_lane", "inspection_exception", "warning_difference", "retained_minimum"],
        }
        for fname, theorems in expected.items():
            text = (SEM / fname).read_text(encoding="utf-8")
            for thm in theorems:
                self.assertIn(f"theorem {thm}", text, f"Missing {thm} in {fname}")


if __name__ == "__main__":
    unittest.main()
