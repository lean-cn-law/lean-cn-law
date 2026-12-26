# Road Traffic Safety Law: Speed, Following Distance, and Expressway Passage

## Scope and Statutory Sources

This topic formalizes Articles 42–43 and 67–69 (5 articles) of the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) together with Articles 45–46 and 78–85 (10 articles) of the Implementing Regulations (2017 revision). It reuses the three-valued `Fact` model from `Borrowing` and lane definitions from `Lanes`.

## Module and Theorem Mapping

| Module | Articles | Core Semantics and Representative Theorems |
| --- | --- | --- |
| [`Following`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Following.lean) | Law 43 | Same-lane emergency-braking distance and four statutory overtaking prohibitions (`distance_insufficient_iff`, `measured_gap_at_or_above_iff`, `oncoming_meeting_suffices`, `emergency_task_is_required_for_item_three`) |
| [`Speed`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Speed.lean) | Law 42; Reg 45–46 | Sign/marking speed limits, default urban/highway ceilings (30/40/50/70 km/h), five special-condition 30/15 km/h caps, and 50 m visibility boundary (`at_or_below_ceiling_iff`, `within_two_candidate_ceilings_iff`, `visibility_condition_iff`, `marking_disables_default_limits`) |
| [`Expressway`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Expressway.lean) | Reg 78–81 | Expressway vehicle caps (120/100/80), lane minimums (110/100/90/60), ramp entry/exit, ordinary following gap (including exact 100 km/h unspecified endpoint), and three low-visibility tiers (`speed_range_iff`, `ordinary_gap_boundary`, `poor_visibility_retains_high_speed_gap`, `visibility_tiers_iff`) |
| [`ExpresswayAccess`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/ExpresswayAccess.lean) | Law 67, 69; Reg 82–85 | Prohibited expressway entrants and 70 km/h design-speed floor, 120 km/h posted ceiling cap, ban on stopping moving vehicles for inspection, five expressway conduct bans and emergency-lane exception, and urban-expressway reference scope (`design_speed_prohibition_iff`, `posted_ceiling_prohibition_iff`, `emergency_lane_use_depends_on_emergency`) |
| [`ExpresswayIncident`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/ExpresswayIncident.lean) | Law 68 | Breakdown incorporation of Law 52 (`decide +kernel` cross-article reference), warning sign beyond 150 m, evacuation to right shoulder/emergency lane, and rescue/clearance vehicle towing (`incident_citations_resolve`, `warning_distance_iff`, `towing_trigger_iff`) |
| [`SpeedReview`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/SpeedReview.lean) | Law 42–43, 68; Reg 44–46, 79, 81–82, 85 | Qualitative night duties with marking-only speed (`night_marking`), junction borrowing vs. overtaking ban (`junction_borrowing`), exit deceleration ordering (`exit_order`), exact 50 m visibility divergence between Reg 46(3) and Reg 81(2) (`special_weather_difference`), and urban-expressway gap switch (`section_reference`, `urban_gap_switch`) |
| [`HighwayAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/HighwayAcceptance.lean) | Law 67–69; Reg 78–85 | Tiered vs. cumulative low-visibility gap readings (`reading_difference`, `equality_gap`, `fast_gap_agreement`), lane bound compatibility (`compatible_lane`), suspension of ordinary 60 km/h floor under low visibility (`retained_minimum`), inspection exception, and broad-warning comparison (`inspection_exception`, `warning_difference`, `breakdown_response`) |

## Modeling Boundaries and Non-Claims

- All speeds use exact integer metres per hour (`m/h`) and all visibility/distance measurements use exact integer millimetres (`mm`), avoiding floating-point rounding.
- Under Reg 80, exactly 100 km/h (`100000 m/h`) is explicitly retained as `.exact100Unspecified` rather than silently assigned to either strict inequality branch.
- `special_weather_difference` (exact 50 m visibility, 30–40 km/h) and `reading_difference` (tiered vs. cumulative low-visibility gap floors between 50 m and 100 m) characterize literal textual deltas only and do not adjudicate enforcement or judicial priority.
- Reg 85(1) extends Regulations Section 5 to urban expressways by reference, whereas Law Arts. 67–69 remain scoped literally to expressways (`Road.expresswayScope`).

## Registered proofs under the Road Traffic Safety Law

| Article | Question | Namespace | Theorem |
| --- | --- | --- | --- |
| 42 | Night-time markings, safe speed and speed reduction | `CnLaw.Semantics.RoadTrafficSpeedReview` | `night_marking` |
| 43 | Insufficient same-lane following distance | `CnLaw.Semantics.RoadTrafficFollowing` | `distance_insufficient_iff` |
| 67 | Maximum design speed threshold for other motor vehicles | `CnLaw.Semantics.RoadTrafficExpresswayAccess` | `design_speed_prohibition_iff` |
| 68 | When a rescue or clearance vehicle is required | `CnLaw.Semantics.RoadTrafficExpresswayIncident` | `towing_trigger_iff` |
| 69 | Urgent police duties and expressway inspection stops | `CnLaw.Semantics.RoadTrafficHighwayAcceptance` | `inspection_exception` |
