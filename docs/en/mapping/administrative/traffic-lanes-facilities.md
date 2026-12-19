# Road Traffic Safety Law: Lanes, Pedestrians, and Signal Facilities (Batch T03)

## Scope and Statutory Sources

This batch formalizes Articles 25–37, 39–41, and 58–66 (25 articles) of the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) together with Articles 29–37, 39–44, and 71–77 (22 articles) of the Implementing Regulations (2017 revision). It reuses the three-valued `Fact` model from T01 and public interfaces from T02 without modifying any T01 or T02 files.

## Module and Theorem Mapping

| Module | Articles | Core Semantics and Representative Theorems |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.RoadTraffic.Lanes` | Law 35–37, 39–41; Reg 44 | Right-hand travel, lane separation, dedicated-lane exclusivity, traffic management and control, fast/slow lane borrowing and lane-change protection (`dedicated_exclusion`, `control_power_iff`, `notice_iff`, `lane_count_iff`, `borrowing_preserves_protection`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Pedestrian` | Law 61–66; Reg 74–77 | Walking routes, pedestrian crossing hierarchy, escort and blind-pedestrian duties, level-crossing duties, pedestrian/passenger prohibitions, and two-abreast formation cap (`facility_excludes_crosswalk_fallback`, `rail_fallback_iff`, `row_too_wide_iff`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Indications` | Law 25–27; Reg 29–32, 39–43 | National traffic signal taxonomy, installation compliance, restrictive-change notice, crosswalk/lane/arrow/flashing-yellow/level-crossing displays, and pairing with Law 65 (`restrictive_change_notice`, `unattended_requires_advance`, `red_options_iff`, `lane_no_simultaneous_permission_and_ban`, `rail_permission_iff`, `red_crosswalk_pair`, `red_rail_blocks_fallback`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Works` | Law 31–32, 39; Reg 35 | Non-traffic occupation ban, dual prior consents for engineering works, site protection and reopening acceptance, detour vs. temporary passage, and 5-day closure notice vs. Law 39 general notice (`reopening_iff`, `additional_consent`, `detour_alternatives`, `notice_boundary`, `emergency_does_not_cancel_general_trigger`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.Facilities` | Law 28–30, 33–34; Reg 33–34, 36–37 | Signal-facility protection and sight-distance clearance, hazard reporting, damage repair and cross-paragraph `"前款"` resolution, municipal parking-space authority delta, frontage crosswalks, and dangerous-segment protection (`police_response_iff`, `warning_preserves_repair`, `municipal_marking_iff`, `regulation_implies_law`, `marking_scope_difference_iff`, `improvement_iff`, `facility_citations_resolve`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.NonMotorUse` | Law 58–60; Reg 71–73 | 15 km/h cap in non-motor lanes and borrowing scope boundary, parking obstruction, exact millimetre cargo limits, 12/16-year minimum ages and multi-rider bicycles, animal-cart departure tethering, and 4 m narrow-road overtaking ban (`speed_violation_iff`, `borrowing_scope_boundary`, `no_parking_place_iff`, `bicycle_lateral_breach`, `underage_iff`, `multiple_riders_iff`, `joint_compliance_iff`, `narrow_road_iff`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.WalkingAcceptance` | Law 61–66; Reg 74–77 | Exact route-satisfaction delta between Law 62 and Reg 75 when both a facility and crosswalk exist (`choice_difference`, `choice_inclusion`), escort and level-crossing acceptance (`escort_cases`, `rail_cases`), and universal prohibition/formation characterizations (`conduct_cases`, `formation_cases`) |
| `CnLaw.Semantics.Administrative.RoadTraffic.LaneAcceptance` | Law 35–37, 39–41; Reg 44 | Lane-separation and dedicated-lane breaches (`role_space`, `dedicated_iff`), enumerated/comparable management measures and notice ordering (`management_iff`, `notice_order`), traffic-control grounds (`control_iff`), and hypothetical fast-lane borrowing vs. dedicated-lane overlap (`borrowing_overlap_iff`) |

## Modeling Boundaries and Non-Claims

- Every module evaluates local statutory triggers independently; a negative trigger under one rule does not establish overall legality.
- The emergency exception in Reg 35(2) waives only the 5-day closure notice rule and does not cancel the general advance-notice trigger under Law 39 (`emergency_does_not_cancel_general_trigger`); the two triggers remain separately assessed by their respective statutory actors.
- The 15 km/h cap in Law 58 applies textually when travelling inside a non-motor lane and does not trigger during a lawful adjacent motor-lane borrowing manoeuvre (`borrowing_scope_boundary`); this does not imply absence of other speed or safety duties.
- Under Reg 75, an available pedestrian crossing facility takes priority over a marked crosswalk, whereas Law 62 lists them disjunctively; `choice_difference` isolates the exact input where the two readings diverge.
