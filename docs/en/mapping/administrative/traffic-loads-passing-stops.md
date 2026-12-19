# Road Traffic Safety Law: Loads, Breakdowns, Passing, and Temporary Stops (Batch T06)

## Scope and Statutory Sources

This batch formalizes Articles 45–46 and 48–56 (11 articles) of the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) together with Articles 47–50 and 53–67 (19 articles) of the Implementing Regulations (2017 revision). It reuses interfaces from T01, T03, and T05 without modifying any T01–T05 files.

## Module and Theorem Mapping

| Module | Articles | Core Semantics and Representative Theorems |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.RoadTraffic.Loads` | Law 48–51; Reg 54–55, 83, 85 | Cargo mass/millimetre height/roof-rack ceilings, 10% exempt-child cap on full coaches, urban-expressway truck-worker overlap, and motorcycle passenger bans (`ground_limit_iff`, `rack_breach_iff`, `full_coach_difference_iff`, `urban_expressway_overlap`, `truck_cap_boundary`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Towing` | Reg 56, 61; Law 67, 68(2) | Trailer towing rules and 700 kg small-car boundary, 4–10 m open soft-link interval and rigid-link rule for brake failure, and specialist clearance vehicle requirement (`noncaravan_limit_iff`, `soft_distance_iff`, `failed_brakes_require_rigid`, `no_unlit_tow`, `specialist_necessary`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Warnings` | Law 52; Reg 57–60 | Disjointness of single warning sign between 50–100 m and >150 m expressway rules, nine turn-signal manoeuvres, fog hazards, and close-following no-high-beam vs. night beam alternation (`no_single_sign`, `expressway_distance_priority`, `fog_hazards_retained`, `beam_overlap`, `beam_pair_iff`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Passing` | Law 45; Reg 47–50, 53 | Queue alternation and zipper-merge implication, overtaking signals and yielding, narrow-slope obstruction opposing priority claims, 150 m dipped-beam threshold, and U-turn literal-OR vs. harmonized readings (`zipper_implies_alternation`, `no_horn_signal_iff`, `slope_overlap_iff`, `switch_threshold_iff`, `isolated_or_overlap`, `reconciled_excludes_ban`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Special` | Law 53–55; Reg 66–67 | Emergency-vehicle exemptions and cross-paragraph `"前款"` resolution (`decide +kernel`), siren-ban overlap, cleaning-vehicle no-wrong-way rule, tractor bans, and residential-area duties (`siren_overlap_iff`, `emergency_exemption_iff`, `lane_exception_preserves_direction`, `tractor_expressway_consistency`, `local_posted_iff`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Stops` | Law 46, 56; Reg 62–65 | Level-crossing fallback, sidewalk parking incorporation of Law 33 (`decide +kernel`), 50 m landmark and 30 m facility stopping bans, 4-hour/20-minute exact second boundaries, and horn-ban overlap (`rail_fallback_iff`, `narrow_ban_iff`, `facility_ban_iff`, `facility_exception_preserves_landmark`, `rest_breach_iff`, `horn_overlap_iff`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.MotorReview` | Reg 48, 55–57, 61–63, 66 | Uphill/downhill obstructed-slope meeting comparison, recovery vs. truck workers/trailers, advance turn-signal ordering, moving-door overlap, and 4-hour short-break aggregation delta (`descending_overlap_iff`, `worker_during_recovery`, `trailer_during_recovery`, `timing_iff`, `roadside_overlap`, `short_break_difference`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.SpeedAcceptance` | Law 42–43; Reg 45–50 | Universal acceptance for posted/default/special speed limits, strict overtaking return sequence, impossibility of strict passing order under opposing slope claims, and multi-site U-turn/reversing checks (`speed_duties`, `road_defaults`, `special_grounds`, `passing_order`, `slope_pair_iff`, `strict_order_impossible`, `turn_clear`, `reverse_clear`) |

## Modeling Boundaries and Non-Claims

- All lengths/distances use exact integer millimetres (`mm`), masses use exact grams (`g`), and driving/rest durations use exact seconds (`s`), avoiding floating-point rounding.
- Opposing narrow-slope priority claims (`slope_overlap_iff`, `strict_order_impossible`), expressway crash-only 150 m extension (`distanceRule`), urban-expressway truck-worker overlap (`urban_expressway_overlap`), and 4-hour short-break aggregation (`short_break_difference`) capture literal triggers or explicit interpretive switches without adjudicating priority.
- Both the isolated disjunctive reading (`literalUTurnPermission`) and harmonized reading (`harmonizedUTurnPermission`) of Reg 49(2) are preserved alongside the non-interference duty.
