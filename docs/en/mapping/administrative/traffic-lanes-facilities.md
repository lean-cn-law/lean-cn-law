# Road Traffic Safety Law: Lanes, Pedestrians, and Signal Facilities

## Scope and Statutory Sources

This topic formalizes Articles 25–37, 39–41, and 58–66 (25 articles) of the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) together with Articles 29–37, 39–44, and 71–77 (22 articles) of the Implementing Regulations (2017 revision). It reuses the three-valued `Fact` model from `Borrowing` and existing shared road-traffic interfaces.

The [paragraph and item index](../../../../CnLaw/Semantics/Administrative/RoadTraffic/PassageScope.lean) spans 24 provisions across the five passage topics. It distinguishes conditions and exceptions such as the three duties of motorists toward pedestrians in Article 47 (slowing down, stopping to yield, and giving way on unsignalled roads). It adds no national proof registrations. A text match does not establish that every extracted record has been verified.

## Module and Theorem Mapping

| Module | Articles | Core Semantics and Representative Theorems |
| --- | --- | --- |
| [`Lanes`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Lanes.lean) | Law 35–37, 39–41; Reg 44 | Right-hand travel, lane separation, dedicated-lane exclusivity, traffic management and control, fast/slow lane borrowing and lane-change protection (`dedicated_exclusion`, `control_power_iff`, `notice_iff`, `lane_count_iff`, `borrowing_preserves_protection`) |
| [`Pedestrian`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Pedestrian.lean) | Law 61–66; Reg 74–77 | Walking routes, pedestrian crossing hierarchy, escort and blind-pedestrian duties, level-crossing duties, pedestrian/passenger prohibitions, and two-abreast formation cap (`facility_excludes_crosswalk_fallback`, `rail_fallback_iff`, `row_too_wide_iff`) |
| [`Indications`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Indications.lean) | Law 25–27; Reg 29–32, 39–43 | National traffic signal taxonomy, installation compliance, restrictive-change notice, crosswalk/lane/arrow/flashing-yellow/level-crossing displays, and pairing with Law 65 (`restrictive_change_notice`, `unattended_requires_advance`, `red_options_iff`, `lane_no_simultaneous_permission_and_ban`, `rail_permission_iff`, `red_crosswalk_pair`, `red_rail_blocks_fallback`) |
| [`Works`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Works.lean) | Law 31–32, 39; Reg 35 | Non-traffic occupation ban, dual prior consents for engineering works, site protection and reopening acceptance, detour vs. temporary passage, and 5-day closure notice vs. Law 39 general notice (`reopening_iff`, `additional_consent`, `detour_alternatives`, `notice_boundary`, `emergency_does_not_cancel_general_trigger`) |
| [`Facilities`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/Facilities.lean) | Law 28–30, 33–34; Reg 33–34, 36–37 | Signal-facility protection and sight-distance clearance, hazard reporting, damage repair and cross-paragraph `"前款"` resolution, municipal parking-space authority delta, frontage crosswalks, and dangerous-segment protection (`police_response_iff`, `warning_preserves_repair`, `municipal_marking_iff`, `regulation_implies_law`, `marking_scope_difference_iff`, `improvement_iff`, `facility_citations_resolve`) |
| [`NonMotorUse`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/NonMotorUse.lean) | Law 58–60; Reg 71–73 | 15 km/h cap in non-motor lanes and borrowing scope boundary, parking obstruction, exact millimetre cargo limits, 12/16-year minimum ages and multi-rider bicycles, animal-cart departure tethering, and overtaking ban on narrow roads or bridges under 4 m wide (`speed_violation_iff`, `borrowing_scope_boundary`, `no_parking_place_iff`, `bicycle_lateral_breach`, `underage_iff`, `multiple_riders_iff`, `joint_compliance_iff`, `narrow_road_iff`) |
| [`WalkingAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/WalkingAcceptance.lean) | Law 61–66; Reg 74–77 | Exact route-satisfaction delta between Law 62 and Reg 75 when both a facility and crosswalk exist (`choice_difference`, `choice_inclusion`), escort and level-crossing acceptance (`escort_cases`, `rail_cases`), and universal prohibition/formation characterizations (`conduct_cases`, `formation_cases`) |
| [`LaneAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/LaneAcceptance.lean) | Law 35–37, 39–41; Reg 44 | Lane-separation and dedicated-lane breaches (`role_space`, `dedicated_iff`), enumerated/comparable management measures and notice ordering (`management_iff`, `notice_order`), traffic-control grounds (`control_iff`), and hypothetical fast-lane borrowing vs. dedicated-lane overlap (`borrowing_overlap_iff`) |

## Modeling Boundaries and Non-Claims

- Every module evaluates local statutory triggers independently; a negative trigger under one rule does not establish overall legality.
- The emergency exception in Reg 35(2) waives only the 5-day closure notice rule and does not cancel the general advance-notice trigger under Law 39 (`emergency_does_not_cancel_general_trigger`); the two triggers remain separately assessed by their respective statutory actors.
- The 15 km/h cap in Law 58 applies textually when travelling inside a non-motor lane and does not trigger during a lawful adjacent motor-lane borrowing manoeuvre (`borrowing_scope_boundary`); this does not imply absence of other speed or safety duties.
- Under Reg 75, an available pedestrian crossing facility takes priority over a marked crosswalk, whereas Law 62 lists them disjunctively; `choice_difference` isolates the exact input where the two readings diverge.
- Law 60 independently requires anyone driving an animal-drawn cart to dismount and lead the animal across a road. Outside crossings, the model applies the second sentence of Regulation 73(3) to two-wheeled carts on the listed sections, including narrow roads or bridges under 4 m wide. An all-road reading would also cover a two-wheeled cart travelling along an ordinary section.

## Registered proofs under the Road Traffic Safety Law

| Article | Question | Namespace | Theorem |
| --- | --- | --- | --- |
| 25 | Timely signal changes, advance notice and broad publicity for restrictive changes | `CnLaw.Semantics.RoadTrafficIndications` | `signal_change_duties_iff` |
| 27 | Advance warning at unstaffed rail crossings | `CnLaw.Semantics.RoadTrafficIndications` | `unattended_requires_advance` |
| 30 | When traffic authorities must respond to damage | `CnLaw.Semantics.RoadTrafficFacilities` | `police_response_iff` |
| 32 | Additional consent for road works | `CnLaw.Semantics.RoadTrafficWorks` | `additional_consent` |
| 33 | Differences in who may mark parking spaces | `CnLaw.Semantics.RoadTrafficFacilities` | `marking_scope_difference_iff` |
| 35 | Who must keep right and which space to use | `CnLaw.Semantics.RoadTrafficLaneAcceptance` | `role_space` |
| 37 | Access to dedicated lanes | `CnLaw.Semantics.RoadTrafficLaneAcceptance` | `dedicated_iff` |
| 39 | Timing of notice relative to implementation | `CnLaw.Semantics.RoadTrafficLaneAcceptance` | `notice_order` |
| 40 | Conditions for traffic control | `CnLaw.Semantics.RoadTrafficLaneAcceptance` | `control_iff` |
| 41 | Authority to set other passage rules | `CnLaw.Semantics.RoadTrafficLaneAcceptance` | `assignment_iff` |
| 58 | Lane speed limits during borrowing | `CnLaw.Semantics.RoadTrafficNonMotorUse` | `borrowing_scope_boundary` |
| 59 | Obstruction where no parking place is set | `CnLaw.Semantics.RoadTrafficNonMotorUse` | `no_parking_place_iff` |
| 60 | Leaving an animal-drawn vehicle and tethering | `CnLaw.Semantics.RoadTrafficNonMotorUse` | `joint_compliance_iff` |
| 61 | Sidewalk availability and walking position | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `sidewalk_cases` |
| 62 | Crossing facilities and signals | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `crossing_cases` |
| 63 | Prohibited pedestrian conduct | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `conduct_cases` |
| 64 | When an escort is required | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `escort_cases` |
| 65 | Rail crossing signals, staff and safety checks | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `rail_cases` |
| 66 | Passenger bans on carrying dangerous goods, throwing items outside and affecting safe driving | `CnLaw.Semantics.RoadTrafficWalkingAcceptance` | `passenger_conduct_iff` |
