"""Z3 boundary and corpus-integrity regressions for T04 road-traffic junction and non-motor acceptance."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]
SEM = ROOT / "CnLaw/Semantics/Administrative/RoadTraffic"


class TrafficJunctionAcceptanceTest(unittest.TestCase):
    def test_pinned_corpus_digests(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            actual = hashlib.sha256((ROOT / "corpus" / f"{name}.md").read_bytes()).hexdigest()
            self.assertEqual(actual, expected)

    def test_reg38_fallback_and_signal_concurrent_pairs(self):
        nm_light, cw_light, motor_governs, officer = z3.Bools(
            "nm_light cw_light motor_governs officer"
        )
        fallback_applies = z3.And(z3.Not(nm_light), z3.Not(cw_light), motor_governs, z3.Not(officer))

        s_ok = z3.Solver()
        s_ok.add(fallback_applies)
        self.assertEqual(s_ok.check(), z3.sat)

        s_cw = z3.Solver()
        s_cw.add(cw_light, fallback_applies)
        self.assertEqual(s_cw.check(), z3.unsat)

        entered, on_carriageway = z3.Bools("entered on_carriageway")
        centre_wait_pair = z3.And(entered, on_carriageway)
        s_wait = z3.Solver()
        s_wait.add(centre_wait_pair)
        self.assertEqual(s_wait.check(), z3.sat)

        s_refuge = z3.Solver()
        s_refuge.add(entered, z3.Not(on_carriageway), centre_wait_pair)
        self.assertEqual(s_refuge.check(), z3.unsat)

    def test_reg51_lighting_scope_and_reg69_lookout_deltas(self):
        # LightingScope delta: allTurns vs leftOnly differs iff movement == right
        m_left, m_right, m_straight, night = z3.Bools("m_left m_right m_straight night")
        exactly_one = z3.PbEq([(m_left, 1), (m_right, 1), (m_straight, 1)], 1)
        all_turns_ind = z3.Or(m_left, m_right)
        left_only_ind = m_left

        s_delta = z3.Solver()
        s_delta.add(exactly_one, all_turns_ind, z3.Not(left_only_ind))
        self.assertEqual(s_delta.check(), z3.sat)
        self.assertTrue(z3.is_true(s_delta.model().eval(m_right)))

        # Second conjunct: allNight vs allTurns low-beam delta at night holds on straight
        s_night = z3.Solver()
        s_night.add(exactly_one, night, z3.Not(z3.And(all_turns_ind, night)))
        self.assertEqual(s_night.check(), z3.sat)
        self.assertTrue(z3.is_true(s_night.model().eval(m_straight)))

        # Reg 69(2) lookout syntactic delta: slow ∨ (stop ∧ look) vs (slow ∨ stop) ∧ look
        slow, stop, look = z3.Bools("slow stop look")
        reading_a = z3.Or(slow, z3.And(stop, look))
        reading_b = z3.And(z3.Or(slow, stop), look)

        s_look = z3.Solver()
        s_look.add(reading_a, z3.Not(reading_b))
        self.assertEqual(s_look.check(), z3.sat)
        m = s_look.model()
        self.assertTrue(z3.is_true(m.eval(slow)))
        self.assertTrue(z3.is_false(m.eval(look)))

        s_rev = z3.Solver()
        s_rev.add(reading_b, z3.Not(reading_a))
        self.assertEqual(s_rev.check(), z3.unsat)

    def test_law38_three_tier_hierarchy_partition(self):
        officer, lights, signs, markings = z3.Bools("officer lights signs markings")
        tier_officer = officer
        tier_signals = z3.And(z3.Not(officer), z3.Or(lights, signs, markings))
        tier_safe = z3.And(z3.Not(officer), z3.Not(lights), z3.Not(signs), z3.Not(markings))

        s_excl = z3.Solver()
        s_excl.add(z3.Or(
            z3.And(tier_officer, tier_signals),
            z3.And(tier_officer, tier_safe),
            z3.And(tier_signals, tier_safe),
        ))
        self.assertEqual(s_excl.check(), z3.unsat)

        s_exh = z3.Solver()
        s_exh.add(z3.Not(z3.Or(tier_officer, tier_signals, tier_safe)))
        self.assertEqual(s_exh.check(), z3.unsat)

    def test_t04_modules_and_key_theorems_present(self):
        expected = {
            "JunctionReview.lean": [
                "fallback_iff", "pedestrian_entry_iff", "centre_wait_iff",
                "red_lane_pair_iff", "rider_age_scope", "centre_sides",
                "motor_dynamic_paths", "cycle_dynamic_paths", "lane_complete",
            ],
            "CycleAcceptance.lean": [
                "lane_and_safety", "crossing_breaches", "crossing_overlap",
                "borrowing_iff", "pilot_alignment", "cargo_limits", "conduct72", "cart60_iff",
            ],
            "MotorJunctionAcceptance.lean": [
                "green_release", "red_right", "guide_and_queue",
                "lighting_scope", "opposing_scope", "direct52", "right_queue_iff",
            ],
            "CycleJunctionAcceptance.lean": [
                "shared_scope", "stop_positions", "right_branches",
                "lookout_difference", "unresolved_iff", "strict_order_impossible",
            ],
            "SignalAcceptance.lean": [
                "national_scope", "colour_meanings", "rail_protection_iff",
                "intervention_iff", "placement_iff", "direction_iff", "warning_iff", "rail_complete",
            ],
        }
        for fname, theorems in expected.items():
            text = (SEM / fname).read_text(encoding="utf-8")
            for thm in theorems:
                self.assertIn(f"theorem {thm}", text, f"Missing {thm} in {fname}")


if __name__ == "__main__":
    unittest.main()
