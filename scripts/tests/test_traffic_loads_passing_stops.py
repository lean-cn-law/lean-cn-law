"""Z3 boundary and corpus-integrity regressions for road-traffic loads, towing, warnings, passing, and stops."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]
SEM = ROOT / "CnLaw/Semantics/Administrative/RoadTraffic"


class TrafficLoadsPassingStopsTest(unittest.TestCase):
    def test_pinned_corpus_digests(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            actual = hashlib.sha256((ROOT / "corpus" / f"{name}.md").read_bytes()).hexdigest()
            self.assertEqual(actual, expected)

    def test_coach_exempt_children_ten_percent_and_warning_sign_disjointness(self):
        cap, exempt = z3.Ints("cap exempt")
        law49_breach = cap + exempt > cap
        reg55_full_ok = 10 * exempt <= cap

        s_diff = z3.Solver()
        s_diff.add(cap >= 1, exempt >= 0, law49_breach, reg55_full_ok)
        self.assertEqual(s_diff.check(), z3.sat)
        m = s_diff.model()
        self.assertGreater(m.eval(exempt).as_long(), 0)
        self.assertLessEqual(10 * m.eval(exempt).as_long(), m.eval(cap).as_long())

        # Single warning sign cannot satisfy both [50m, 100m] and >150m
        dist_mm = z3.Int("dist_mm")
        s_sign = z3.Solver()
        s_sign.add(dist_mm >= 50000, dist_mm <= 100000, dist_mm > 150000)
        self.assertEqual(s_sign.check(), z3.unsat)

    def test_soft_tow_open_interval_and_rest_breach_second_boundaries(self):
        tow_mm = z3.Int("tow_mm")
        soft_ok = z3.And(tow_mm > 4000, tow_mm < 10000)
        for edge in (4000, 10000):
            s = z3.Solver()
            s.add(tow_mm == edge, soft_ok)
            self.assertEqual(s.check(), z3.unsat)

        # Short-break aggregation delta: 0 < r < 1200, a <= 14400, b <= 14400, a + b > 14400
        a, r, b = z3.Ints("a r b")
        resumed_breach = z3.If(r < 1200, a + b > 14400, b > 14400)
        separate_ok = z3.If(r == 0, a + b <= 14400, z3.And(a <= 14400, b <= 14400))
        s_break = z3.Solver()
        s_break.add(a >= 0, r >= 0, b >= 0, resumed_breach, separate_ok)
        self.assertEqual(s_break.check(), z3.sat)
        m = s_break.model()
        self.assertGreater(m.eval(r).as_long(), 0)
        self.assertLess(m.eval(r).as_long(), 1200)
        self.assertGreater(m.eval(a).as_long() + m.eval(b).as_long(), 14400)

    def test_narrow_slope_opposing_claims_and_uturn_reading_delta(self):
        # Strict order impossibility when both uphill and downhill claims hold
        up_t, down_t = z3.Ints("up_t down_t")
        s_order = z3.Solver()
        s_order.add(up_t < down_t, down_t < up_t)
        self.assertEqual(s_order.check(), z3.unsat)

        # Reg 49(2) literal-OR overlap: (u ∨ l) ∧ (¬u ∨ ¬l) iff u ≠ l
        no_u, no_l = z3.Bools("no_uturn no_left")
        ban = z3.Or(no_u, no_l)
        lit_perm = z3.Or(z3.Not(no_u), z3.Not(no_l))
        s_u = z3.Solver()
        s_u.add(ban, lit_perm, no_u == no_l)
        self.assertEqual(s_u.check(), z3.unsat)

    def test_flooded_passage_and_ferry_compliance_three_valued_boundaries(self):
        # Three-valued encoding: 0=no, 1=unknown, 2=yes
        def k_and(a, b):
            return z3.If(z3.Or(a == 0, b == 0), 0, z3.If(z3.And(a == 2, b == 2), 2, 1))

        def k_or(a, b):
            return z3.If(z3.Or(a == 2, b == 2), 2, z3.If(z3.And(a == 0, b == 0), 0, 1))

        def k_not(a):
            return z3.If(a == 2, 0, z3.If(a == 0, 2, 1))

        # Reg 64: inspected & safe but fast -> must be .no (0); safe unknown -> must be .unknown (1)
        ins, safe, slow = z3.Ints("ins safe slow")
        flooded = k_and(ins, k_and(safe, slow))
        s_fast = z3.Solver()
        s_fast.add(ins == 2, safe == 2, slow == 0, flooded != 0)
        self.assertEqual(s_fast.check(), z3.unsat)

        s_unk = z3.Solver()
        s_unk.add(ins == 2, safe == 1, slow == 2, flooded != 1)
        self.assertEqual(s_unk.check(), z3.unsat)

        # Reg 65(2): obeyed & assigned, not boarding, not queued -> must be .no (0)
        obey, assigned, queued, boarding, ferry_slow = z3.Ints("obey assigned queued boarding ferry_slow")
        ferry = k_and(obey, k_and(assigned, queued))
        ferry = k_and(ferry, k_or(k_not(boarding), ferry_slow))
        s_jump = z3.Solver()
        s_jump.add(obey == 2, assigned == 2, queued == 0, boarding == 0, ferry_slow == 0, ferry != 0)
        self.assertEqual(s_jump.check(), z3.unsat)

        # Non-boarding stage does not fail on lowSpeed alone
        s_wait = z3.Solver()
        s_wait.add(obey == 2, assigned == 2, queued == 2, boarding == 0, ferry_slow == 0, ferry != 2)
        self.assertEqual(s_wait.check(), z3.unsat)

    def test_t06_modules_and_key_theorems_present(self):
        expected = {
            "Loads.lean": ["ground_limit_iff", "full_coach_difference_iff", "urban_expressway_overlap", "truck_cap_boundary"],
            "Towing.lean": ["trailer_carrying_people_forbidden", "noncaravan_limit_iff", "soft_distance_iff", "failed_brakes_require_rigid", "specialist_necessary"],
            "Warnings.lean": ["no_single_sign", "expressway_distance_priority", "fog_hazards_retained", "beam_pair_iff"],
            "Passing.lean": ["zipper_implies_alternation", "slope_overlap_iff", "switch_threshold_iff", "isolated_or_overlap"],
            "Special.lean": ["siren_overlap_iff", "emergency_exemption_iff", "lane_exception_preserves_direction", "special_citations_resolve"],
            "Stops.lean": [
                "rail_fallback_iff",
                "flooded_passage_yes_iff",
                "flooded_passage_no_iff",
                "flooded_passage_unknown_iff",
                "ferry_compliance_yes_iff",
                "ferry_compliance_no_iff",
                "ferry_compliance_unknown_iff",
                "narrow_ban_iff",
                "facility_ban_iff",
                "rest_breach_iff",
                "stop_citations_resolve",
            ],
            "MotorReview.lean": ["descending_overlap_iff", "worker_during_recovery", "timing_iff", "short_break_difference"],
            "SpeedAcceptance.lean": ["speed_duties", "passing_order", "slope_pair_iff", "strict_order_impossible", "turn_clear"],
        }
        for fname, theorems in expected.items():
            text = (SEM / fname).read_text(encoding="utf-8")
            for thm in theorems:
                self.assertIn(f"theorem {thm}", text, f"Missing {thm} in {fname}")


if __name__ == "__main__":
    unittest.main()
