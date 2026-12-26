"""Z3 boundary and corpus-integrity regressions for T03 road-traffic lanes, pedestrians, and facilities."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]
SEM = ROOT / "CnLaw/Semantics/Administrative/RoadTraffic"


class TrafficLanesFacilitiesTest(unittest.TestCase):
    def test_pinned_corpus_digests(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            actual = hashlib.sha256((ROOT / "corpus" / f"{name}.md").read_bytes()).hexdigest()
            self.assertEqual(actual, expected)

    def test_dedicated_lane_overlap_and_two_lane_boundary(self):
        lanes = z3.Int("same_direction_motor_lanes")
        dedicated, eligible = z3.Bools("dedicated eligible")
        can_borrow = lanes >= 2
        entry_ban = z3.And(dedicated, z3.Not(eligible))

        s_overlap = z3.Solver()
        s_overlap.add(can_borrow, entry_ban, lanes >= 0)
        self.assertEqual(s_overlap.check(), z3.sat)
        self.assertGreaterEqual(s_overlap.model().eval(lanes).as_long(), 2)

        s_single = z3.Solver()
        s_single.add(lanes == 1, can_borrow)
        self.assertEqual(s_single.check(), z3.unsat)

    def test_works_five_day_notice_and_emergency_general_notice_split(self):
        lead_days = z3.Int("lead_days")
        closure, emergency, direct_decision, announced_before = z3.Bools(
            "closure emergency direct_decision announced_before"
        )
        short_notice = z3.And(closure, z3.Not(emergency), lead_days < 5)
        general_missing = z3.And(direct_decision, z3.Not(announced_before))

        s_split = z3.Solver()
        s_split.add(closure, emergency, direct_decision, z3.Not(announced_before), lead_days == 1)
        s_split.add(z3.Not(short_notice), general_missing)
        self.assertEqual(s_split.check(), z3.sat)

        s_boundary = z3.Solver()
        s_boundary.add(closure, z3.Not(emergency), lead_days == 5, short_notice)
        self.assertEqual(s_boundary.check(), z3.unsat)

    def test_pedestrian_crossing_choice_delta_and_formation_cap(self):
        fac, cw, took_fac, took_cw = z3.Bools("fac cw took_fac took_cw")
        law62_ok = z3.Or(z3.And(fac, took_fac), z3.And(cw, took_cw))
        reg75_ok = z3.Or(z3.And(fac, took_fac), z3.And(z3.Not(fac), cw, took_cw))

        s_delta = z3.Solver()
        s_delta.add(law62_ok, z3.Not(reg75_ok))
        self.assertEqual(s_delta.check(), z3.sat)
        m = s_delta.model()
        self.assertTrue(z3.is_true(m.eval(fac)))
        self.assertTrue(z3.is_true(m.eval(cw)))
        self.assertTrue(z3.is_false(m.eval(took_fac)))
        self.assertTrue(z3.is_true(m.eval(took_cw)))

        s_incl = z3.Solver()
        s_incl.add(reg75_ok, z3.Not(law62_ok))
        self.assertEqual(s_incl.check(), z3.unsat)

        row_n = z3.Int("row_people")
        control = z3.Bool("traffic_control")
        too_wide = z3.And(z3.Not(control), row_n > 2)
        s_row = z3.Solver()
        s_row.add(row_n == 2, too_wide)
        self.assertEqual(s_row.check(), z3.unsat)

    def test_nonmotor_speed_and_cargo_exact_thresholds(self):
        speed_mph = z3.Int("metres_per_hour")
        in_nm_lane = z3.Bool("in_non_motor_lane")
        speed_breach = z3.And(in_nm_lane, speed_mph > 15000)

        s_exact = z3.Solver()
        s_exact.add(in_nm_lane, speed_mph == 15000, speed_breach)
        self.assertEqual(s_exact.check(), z3.unsat)

        s_borrow = z3.Solver()
        s_borrow.add(z3.Not(in_nm_lane), speed_mph == 20000, speed_breach)
        self.assertEqual(s_borrow.check(), z3.unsat)

        width_mm = z3.Int("narrow_road_width_mm")
        no_overtake = width_mm < 4000
        s_4m = z3.Solver()
        s_4m.add(width_mm == 4000, no_overtake)
        self.assertEqual(s_4m.check(), z3.unsat)

    def test_t03_modules_and_key_theorems_present(self):
        expected = {
            "Lanes.lean": ["dedicated_exclusion", "control_power_iff", "borrowing_preserves_protection"],
            "Pedestrian.lean": ["facility_excludes_crosswalk_fallback", "rail_fallback_iff", "row_too_wide_iff"],
            "Indications.lean": ["restrictive_change_notice", "red_options_iff", "lane_no_simultaneous_permission_and_ban", "red_rail_blocks_fallback"],
            "Works.lean": ["reopening_iff", "additional_consent", "notice_boundary", "emergency_does_not_cancel_general_trigger"],
            "Facilities.lean": ["police_response_iff", "warning_preserves_repair", "marking_scope_difference_iff", "facility_citations_resolve"],
            "NonMotorUse.lean": ["speed_violation_iff", "borrowing_scope_boundary", "underage_iff", "joint_compliance_iff", "narrow_road_iff"],
            "WalkingAcceptance.lean": ["crossing_cases", "motor_crossing_cases", "choice_difference", "formation_cases"],
            "LaneAcceptance.lean": ["role_space", "notice_order", "control_iff", "borrowing_overlap_iff"],
        }
        for fname, theorems in expected.items():
            text = (SEM / fname).read_text(encoding="utf-8")
            for thm in theorems:
                self.assertIn(f"theorem {thm}", text, f"Missing {thm} in {fname}")


if __name__ == "__main__":
    unittest.main()
