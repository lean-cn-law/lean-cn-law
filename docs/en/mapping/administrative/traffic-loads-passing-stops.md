# Road Traffic Safety Law: Loads, Breakdowns, Passing, and Temporary Stops

## Scope and Statutory Sources

This topic formalizes Articles 45–46 and 48–56 (11 articles) of the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) together with Articles 47–50 and 53–67 (19 articles) of the Implementing Regulations (2017 revision). It reuses shared interfaces from `Borrowing`, `Facilities`, `Indications`, and the speed/expressway modules.

## Module and Theorem Mapping

| Module | Articles | Core Semantics and Representative Theorems |
| --- | --- | --- |
| [`Loads`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Loads.lean) | Law 48–51; Reg 54–55, 83, 85 | Cargo mass/millimetre height/roof-rack ceilings, 10% exempt-child cap on full coaches, urban-expressway truck-worker overlap, and motorcycle passenger bans (`ground_limit_iff`, `rack_breach_iff`, `full_coach_difference_iff`, `urban_expressway_overlap`, `truck_cap_boundary`) |
| [`Towing`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Towing.lean) | Reg 56, 61; Law 67, 68(2) | Trailer towing rules, two readings of the trailer passenger ban, 700 kg small-car boundary, 4–10 m open soft-link interval and rigid-link rule for brake failure, and specialist clearance vehicle requirement (`trailer_carrying_people_forbidden`, `noncaravan_limit_iff`, `soft_distance_iff`, `failed_brakes_require_rigid`, `no_unlit_tow`, `specialist_necessary`) |
| [`Warnings`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Warnings.lean) | Law 52; Reg 57–60 | Disjointness of single warning sign between 50–100 m and >150 m expressway rules, nine turn-signal manoeuvres, fog hazards, and close-following no-high-beam vs. night beam alternation (`no_single_sign`, `expressway_distance_priority`, `fog_hazards_retained`, `beam_overlap`, `beam_pair_iff`) |
| [`Passing`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Passing.lean) | Law 45; Reg 47–50, 53 | Queue alternation and zipper-merge implication, overtaking signals and yielding, narrow-slope obstruction opposing priority claims, 150 m dipped-beam threshold, and U-turn literal-OR vs. harmonized readings (`zipper_implies_alternation`, `no_horn_signal_iff`, `slope_overlap_iff`, `switch_threshold_iff`, `isolated_or_overlap`, `reconciled_excludes_ban`) |
| [`Special`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Special.lean) | Law 53–55; Reg 66–67 | Emergency-vehicle exemptions and cross-paragraph `"前款"` resolution (`decide +kernel`), siren-ban overlap, cleaning-vehicle no-wrong-way rule, tractor bans, and residential-area duties (`siren_overlap_iff`, `emergency_exemption_iff`, `lane_exception_preserves_direction`, `tractor_expressway_consistency`, `local_posted_iff`) |
| [`Stops`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Stops.lean) | Law 46, 56; Reg 62–65 | Level-crossing fallback, complete three-valued characterizations for flooded-road/bridge passage and ferry queuing/boarding, sidewalk parking incorporation of Law 33 (`decide +kernel`), 50 m landmark and 30 m facility stopping bans, 4-hour/20-minute exact second boundaries, and horn-ban overlap (`rail_fallback_iff`, `flooded_passage_yes_iff`, `flooded_passage_no_iff`, `flooded_passage_unknown_iff`, `ferry_compliance_yes_iff`, `ferry_compliance_no_iff`, `ferry_compliance_unknown_iff`, `narrow_ban_iff`, `facility_ban_iff`, `facility_exception_preserves_landmark`, `rest_breach_iff`, `horn_overlap_iff`) |
| [`MotorReview`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/MotorReview.lean) | Reg 48, 55–57, 61–63, 66 | Uphill/downhill obstructed-slope meeting comparison, recovery vs. truck workers/trailers, advance turn-signal ordering, moving-door overlap, and 4-hour short-break aggregation delta (`descending_overlap_iff`, `worker_during_recovery`, `trailer_during_recovery`, `timing_iff`, `roadside_overlap`, `short_break_difference`) |
| [`SpeedAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/SpeedAcceptance.lean) | Law 42–43; Reg 45–50 | Universal acceptance for posted/default/special speed limits, strict overtaking return sequence, impossibility of strict passing order under opposing slope claims, and multi-site U-turn/reversing checks (`speed_duties`, `road_defaults`, `special_grounds`, `passing_order`, `slope_pair_iff`, `strict_order_impossible`, `turn_clear`, `reverse_clear`) |

## Modeling Boundaries and Non-Claims

- All lengths/distances use exact integer millimetres (`mm`), masses use exact grams (`g`), and driving/rest durations use exact seconds (`s`), avoiding floating-point rounding.
- Opposing narrow-slope priority claims (`slope_overlap_iff`, `strict_order_impossible`), expressway crash-only 150 m extension (`distanceRule`), urban-expressway truck-worker overlap (`urban_expressway_overlap`), and 4-hour short-break aggregation (`short_break_difference`) capture literal triggers or explicit interpretive switches without adjudicating priority.
- Both the isolated disjunctive reading (`literalUTurnPermission`) and harmonized reading (`harmonizedUTurnPermission`) of Reg 49(2) are preserved alongside the non-interference duty.
- Regulation 56 places the passenger ban in item 2. The main model extends it to all eligible towing classes. The comparison confines it to small passenger cars. For one compliant trailer carrying people at equal payload capacities, a truck fails only the broad test. Both tests reject a small passenger car in the example and leave an unknown class undetermined (`passenger_scope_split`). Passing this test alone gives no general permission. Law 51 appears in the module scope but has no separate coverage entry here.

## Registered proofs under the Road Traffic Safety Law

| Article | Question | Namespace | Theorem |
| --- | --- | --- | --- |
| 45 | One vehicle per lane implies alternating passage | `CnLaw.Semantics.RoadTrafficPassing` | `zipper_implies_alternation` |
| 46 | Absence of signals and staff at a rail crossing | `CnLaw.Semantics.RoadTrafficStops` | `rail_fallback_iff` |
| 48 | Highway law referral and traffic safety impact | `CnLaw.Semantics.RoadTrafficLoads` | `highway_referral_independent` |
| 49 | Counting exempt children on a full coach | `CnLaw.Semantics.RoadTrafficLoads` | `full_coach_difference_iff` |
| 50 | Passenger ban for freight vehicles and protection when workers must ride aboard | `CnLaw.Semantics.RoadTrafficLoads` | `freight_passenger_and_worker_iff` |
| 52 | Hazard lights, moving clear, warnings and reporting when a breakdown requires stopping for repairs | `CnLaw.Semantics.RoadTrafficWarnings` | `breakdown_duty_iff` |
| 53 | Conditions for emergency vehicle exemptions | `CnLaw.Semantics.RoadTrafficSpecial` | `emergency_exemption_iff` |
| 54 | Lane exceptions and direction of travel for working vehicles | `CnLaw.Semantics.RoadTrafficSpecial` | `lane_exception_preserves_direction` |
| 55 | Expressway exclusion of tractors | `CnLaw.Semantics.RoadTrafficSpecial` | `tractor_expressway_consistency` |
| 56 | Temporary stops obstructing vehicles or pedestrians and independent location bans | `CnLaw.Semantics.RoadTrafficStops` | `combined_stop_ban_iff` |
