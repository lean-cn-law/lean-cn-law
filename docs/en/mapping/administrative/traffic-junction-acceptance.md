# Road Traffic Safety Law: Junction and Non-Motor Acceptance

## Scope and Statutory Sources

Building on the borrowing, crossing, junction, lane, and signal-facility semantics modules, this topic delivers acceptance and cross-article review proofs for intersections, traffic signals, and non-motor vehicles under the Road Traffic Safety Law of the PRC (2021 amendment, `cn_04_044`) Arts. 25–28, 38, and 57–60 and the Implementing Regulations (2017 revision) Arts. 38–43, 51–52, 68–74, and 77. It newly registers substantive semantic coverage for Law Arts. 26 and 28.

## Module and Theorem Mapping

| Module | Articles | Core Acceptance and Representative Theorems |
| --- | --- | --- |
| [`JunctionReview`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/JunctionReview.lean) | Reg 38–40, 51–52, 68–69, 71–72, 74, 77 | Reg 38(2) motor-light fallback and pedestrian colour meaning (`fallback_iff`, `pedestrian_entry_iff`), concurrent red-crosswalk centre wait vs. carriageway lingering (`centre_wait_iff`), circular red right turn vs. lane-red display (`red_lane_pair_iff`), Reg 72 on-road scope (`rider_age_scope`, `rider_scope`), opposite-side left-turn centre duties (`centre_sides`), and complete Reg 39/40 characterizations (`crosswalk_complete`, `lane_complete`) |
| [`CycleAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/CycleAcceptance.lean) | Law 57–60; Reg 70–73 | Non-motor safety and lane/right-side duties (`lane_and_safety`, `speed_reference`), Reg 70(1) crossing breaches and inconvenient-facility overlap (`crossing_breaches`, `crossing_overlap`), Reg 70(2) borrowing alignment with `Borrowing` (`borrowing_iff`, `return_iff`, `pilot_alignment`), full millimetre cargo limits (`cargo_limits`), and Reg 72/73 + Law 60 acceptance (`conduct72`, `cart60_iff`, `cart73_iff`) |
| [`MotorJunctionAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/MotorJunctionAcceptance.lean) | Reg 38, 51, 52 | Green-signal release and non-obstruction (`green_release`), circular red right turn vs. directional red stop (`red_right`), guide lanes and right-turn queuing (`guide_and_queue`, `right_queue_iff`), Reg 51(3) three lighting-scope readings (`lighting_scope`, `left_lighting`), Reg 51(7) opposing-left scope sensitivity (`opposing_scope`), and uncontrolled-junction Reg 52 acceptance (`gate52`, `direct52`) |
| [`CycleJunctionAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/CycleJunctionAcceptance.lean) | Reg 68, 69 | Reg 68/69 shared four-duty gate (`shared_scope`), stop positions and within-lane right-turn branches (`stop_positions`, `right_branches`), Reg 69(2) `"slow or stop and look"` syntactic-scope comparison (`lookout_difference`), concurrent stop and within-lane turn (`same_rider`), and impossibility of strict literal passing order under reciprocal yield (`unresolved_iff`, `strict_order_impossible`) |
| [`SignalAcceptance`](../../../../CnLaw/Semantics/Administrative/RoadTraffic/SignalAcceptance.lean) | Law 25–28, 38; Reg 41–43 | National uniformity and installation compliance (`national_scope`, `installation_iff`, `change_iff`), basic three-colour meanings (`colour_meanings`), level-crossing protection (`rail_protection_iff`), unauthorized facility intervention and roadside obstruction (`intervention_iff`, `placement_iff`), Law 38 three-tier direction hierarchy (`direction_iff`, `junction_alignment`, `compliance38`), and flashing-yellow / level-crossing signal acceptance (`arrows_complete`, `warning_iff`, `rail_complete`) |

## Modeling Boundaries and Non-Claims

- Every concurrent-trigger theorem (`centre_wait_iff`, `red_lane_pair_iff`, `right_queue_iff`, `crossing_overlap`) reports only that two literal statutory triggers hold simultaneously; it does not adjudicate administrative or judicial priority.
- Interpretive-variant switches (`LightingScope` for Reg 51(3), `opposing51` for Reg 51(7), and `lookout69` for Reg 69(2)) isolate the exact inputs where textual readings diverge without selecting a single binding reading.
- The motor-light fallback under Reg 38(2) does not import the crosswalk-lamp continuation/centre-wait exception from Reg 39; that boundary is preserved explicitly.

## Registered proofs under the Road Traffic Safety Law

| Article | Question | Namespace | Theorem |
| --- | --- | --- | --- |
| 26 | Basic meanings of red, green and yellow lights | `CnLaw.Semantics.RoadTrafficSignalAcceptance` | `colour_meanings` |
| 28 | Scope of unauthorized changes to traffic signals | `CnLaw.Semantics.RoadTrafficSignalAcceptance` | `intervention_iff` |
