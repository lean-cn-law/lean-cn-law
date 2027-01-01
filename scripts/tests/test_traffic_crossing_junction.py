"""Z3 boundary and corpus-integrity regressions for T02 road-traffic crossing and junction modules."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]
SEM = ROOT / "CnLaw/Semantics/Administrative/RoadTraffic"


class TrafficCrossingJunctionTest(unittest.TestCase):
    def test_pinned_corpus_digests(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            actual = hashlib.sha256((ROOT / "corpus" / f"{name}.md").read_bytes()).hexdigest()
            self.assertEqual(actual, expected)

    def test_reciprocal_yield_strict_order_unsat_and_straight_control_sat(self):
        motor_pass, nm_pass = z3.Ints("motor_pass nm_pass")
        motor_yields, nm_yields = z3.Bools("motor_yields nm_yields")
        strict_order = z3.And(
            z3.Implies(motor_yields, nm_pass < motor_pass),
            z3.Implies(nm_yields, motor_pass < nm_pass),
        )
        s_conflict = z3.Solver()
        s_conflict.add(motor_yields, nm_yields, strict_order)
        self.assertEqual(s_conflict.check(), z3.unsat)

        s_straight_ctrl = z3.Solver()
        s_straight_ctrl.add(motor_yields, z3.Not(nm_yields), strict_order, motor_pass >= 0, nm_pass >= 0)
        self.assertEqual(s_straight_ctrl.check(), z3.sat)

    def test_reg70p1_crossing_inconvenient_facility_dual_trigger_vs_convenient_control(self):
        crosswalk, fac_exists, fac_inconv = z3.Bools("crosswalk fac_exists fac_inconv")
        designated = z3.Or(crosswalk, fac_exists)
        fallback = z3.Or(z3.And(z3.Not(crosswalk), z3.Not(fac_exists)), fac_inconv)

        s_dual = z3.Solver()
        s_dual.add(z3.Implies(fac_inconv, fac_exists), designated, fallback)
        self.assertEqual(s_dual.check(), z3.sat)
        self.assertTrue(z3.is_true(s_dual.model().eval(fac_inconv)))

        s_conv = z3.Solver()
        s_conv.add(fac_exists, z3.Not(fac_inconv), fallback)
        self.assertEqual(s_conv.check(), z3.unsat)

    def test_signal_red_right_and_within_lane_exclusions(self):
        is_right, no_obstruct, is_circular_red = z3.Bools("is_right no_obstruct is_circular_red")
        red_right_perm = z3.And(is_circular_red, is_right, no_obstruct)
        red_prohib = z3.And(is_circular_red, z3.Not(red_right_perm))
        s = z3.Solver()
        s.add(red_right_perm, red_prohib)
        self.assertEqual(s.check(), z3.unsat)

        can_turn = z3.Bool("can_turn_in_lane")
        may_turn = z3.And(is_right, can_turn)
        must_wait = z3.And(is_right, z3.Not(can_turn))
        s2 = z3.Solver()
        s2.add(may_turn, must_wait)
        self.assertEqual(s2.check(), z3.unsat)

    def test_t02_modules_and_key_theorems_present(self):
        expected = {
            "Borrowing.lean": ["assessCondition_applies", "right_side_duty_iff", "road_traffic_encounter_boundary"],
            "Crossing.lean": ["crossing_citation_in_force", "dismount_duty_iff", "direct_crossing_requires_confirmed_safety"],
            "JunctionReferences.lean": ["art69_cites_exact_items", "art52_cites_exact_items"],
            "Junction.lean": ["officer_selects_direction", "article44_uncontrolled_also_requires_stop_look", "rule_citations_resolve"],
            "Signal.lean": ["signal_rule_citations_resolve", "yellow_continuation_iff_at_onset", "proved_red_right_permission_excludes_red_prohibition"],
            "NonMotorJunction.lean": ["stop_and_within_lane_permission_require_interpretation", "within_lane_permission_excludes_waiting_under_item_five"],
            "JunctionPairs.lean": ["reciprocal_yield_excludes_literal_strict_order", "controlled_crosswalk_preserves_independent_duties", "sign_and_signal_approaches_keep_separate_duties"],
        }
        for fname, theorems in expected.items():
            text = (SEM / fname).read_text(encoding="utf-8")
            for thm in theorems:
                self.assertIn(f"theorem {thm}", text, f"Missing {thm} in {fname}")


if __name__ == "__main__":
    unittest.main()
