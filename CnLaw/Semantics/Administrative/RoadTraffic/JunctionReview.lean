import CnLaw.Semantics.Administrative.RoadTraffic.NonMotorJunction
import CnLaw.Semantics.Administrative.RoadTraffic.Indications
import CnLaw.Semantics.Administrative.RoadTraffic.NonMotorUse
import CnLaw.Kernel.LegalModel.Attributes

/-! Review of the road-user and junction clauses. A positive pair means
two textual triggers hold, without deciding which rule controls the outcome. -/
namespace CnLaw.Semantics.RoadTrafficJunctionReview

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction (SignalIndication Movement Assessment assessWithOfficer)
open RoadTrafficNonMotorJunction (stopSignalFromMotorFallback stopSignalFromIndication)
open RoadTrafficIndications (LaneDisplay pedestrianResponse laneResponse)
open RoadTrafficPedestrian (prohibited Context)
open RoadTrafficNonMotorUse (Vehicle RiderRule riderRuleApplies underAge)

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothYes (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

/-- Regulation 38(2), joint absence reading. A motor light must govern the
particular approach and user. The two users need not face the same display. -/
@[legal_model] def motorFallback (nonMotorPresent crosswalkPresent governs : Fact) : Fact :=
  nonMotorPresent.negate.both (crosswalkPresent.negate.both governs)

theorem fallback_iff (n p g : Fact) :
    motorFallback n p g = .yes ↔ n = .no ∧ p = .no ∧ g = .yes := by
  cases n <;> cases p <;> cases g <;> decide

theorem fallback_nonmotor_alignment (n p g : Fact) (m : Movement)
    (clear : Fact) (ind : SignalIndication) :
    stopSignalFromMotorFallback m clear n p g ind =
      if motorFallback n p g = .yes then stopSignalFromIndication m clear ind else .unknown := by
  unfold motorFallback stopSignalFromMotorFallback
  cases n.negate.both (p.negate.both g) <;> rfl

/-- Pedestrians must follow the selected motor indication. Art. 39's
already-entered exception concerns a different lamp and is not copied here. -/
@[legal_model] def pedestrianMotorDuty (n p g officer : Fact) : Assessment :=
  assessWithOfficer (motorFallback n p g) officer

theorem pedestrian_fallback_iff (n p g officer : Fact) :
    pedestrianMotorDuty n p g officer = .applies ↔
      n = .no ∧ p = .no ∧ g = .yes ∧ officer = .no := by
  have h (t o : Fact) : assessWithOfficer t o = .applies ↔ t = .yes ∧ o = .no := by
    cases t <;> cases o <;> decide
  simp [pedestrianMotorDuty, h, fallback_iff, and_assoc]

open RoadTrafficIndications (Colour Meaning basicMeaning)

/-- Before entry, carry Law 26's colour meaning only through the applicable
fallback. No vehicle turn exception or crosswalk continuation is imported. -/
@[legal_model] def pedestrianEntry (n p g officer : Fact) (light : Option Colour) : Option Meaning :=
  if pedestrianMotorDuty n p g officer = .applies then light.map basicMeaning else none

theorem pedestrian_entry_iff (n p g o : Fact) (l : Option Colour) (m : Meaning) :
    pedestrianEntry n p g o l = some m ↔
      (n = .no ∧ p = .no ∧ g = .yes ∧ o = .no) ∧ l.map basicMeaning = some m := by
  unfold pedestrianEntry
  rw [← pedestrian_fallback_iff]
  split <;> simp_all

theorem pedestrian_colours :
    pedestrianEntry .no .no .yes .no (some .red) = some .prohibit ∧
    pedestrianEntry .no .no .yes .no (some .green) = some .permit ∧
    pedestrianEntry .no .no .yes .no (some .yellow) = some .warn ∧
    pedestrianEntry .no .no .yes .no none = none ∧
    pedestrianEntry .no .no .yes .yes (some .green) = none ∧
    pedestrianEntry .no .yes .yes .no (some .red) = none := by decide

theorem fallback_controls :
    pedestrianMotorDuty .no .no .yes .no = .applies ∧
    pedestrianMotorDuty .no .yes .yes .no = .triggerAbsent ∧
    pedestrianMotorDuty .yes .no .yes .no = .triggerAbsent ∧
    pedestrianMotorDuty .unknown .no .yes .no = .unknownFacts ∧
    pedestrianMotorDuty .no .no .yes .yes = .reviewOfficerDirection ∧
    stopSignalFromMotorFallback .straight .no .no .no .yes (.red .circular) = .yes := by decide

/-- Non-motor vehicles, Art. 38(1). The caller supplies the governing
indication. The position is observed at onset, not later in the approach. -/
@[legal_model] def nonMotorYellow (ind : SignalIndication) (atOnset : RoadTrafficSignal.ApproachPosition)
    (officer : Fact) : Assessment :=
  let yellow : Fact := match ind with
    | .yellow => .yes
    | .unknown => .unknown
    | _ => .no
  assessWithOfficer (yellow.both atOnset.crossedStopLine) officer

@[legal_model] def nonMotorGreen (ind : SignalIndication) (m : Movement)
    (releasedStraightVehicleOrPedestrian officer : Fact) : Assessment × Assessment :=
  (assessWithOfficer ind.isGreen officer,
   assessWithOfficer (ind.isGreen.both (m.isTurn.both releasedStraightVehicleOrPedestrian)) officer)

theorem yellow_nonmotor_iff (p : RoadTrafficSignal.ApproachPosition) :
    nonMotorYellow .yellow p .no = .applies ↔ p = .pastStopLine := by
  cases p <;> decide

theorem green_nonmotor_pair (m : Movement) (released : Fact) :
    (nonMotorGreen .green m released .no).1 = .applies ∧
    ((nonMotorGreen .green m released .no).2 = .applies ↔
      (m = .left ∨ m = .right) ∧ released = .yes) := by
  cases m <;> cases released <;> decide

theorem nonmotor_controls :
    nonMotorYellow .yellow .pastStopLine .no = .applies ∧
    nonMotorYellow .yellow .outsideJunctionWithoutStopLine .no = .unknownFacts ∧
    nonMotorYellow .yellow .beforeStopLine .no = .triggerAbsent ∧
    nonMotorGreen .green .right .yes .no = (.applies, .applies) ∧
    nonMotorGreen .green .right .yes .yes = (.reviewOfficerDirection, .reviewOfficerDirection) := by decide

/-- Same pedestrian, a red crosswalk lamp and waiting at the road centre
line. Test the broad reading of 74(2) which counts even this wait as lingering.
A refuge outside the carriageway does not activate that prohibition. -/
@[legal_model] def centreWaitPair (entered centreOnCarriageway : Fact) : Fact :=
  let c : Context := ⟨centreOnCarriageway, .unknown, .unknown, .unknown⟩
  (pedestrianResponse .red entered).mayWaitAtCentreOnRed.both (prohibited c .linger)

theorem centre_wait_iff (e c : Fact) :
    centreWaitPair e c = .yes ↔ e = .yes ∧ c = .yes := by
  cases e <;> cases c <;> decide

/-- A right turn on circular red under Art. 38(3), with a separately
observed lane light (Art. 40), not the turn indicator of Art. 41.
Green-arrow direction is immaterial for the lane prohibition. -/
@[legal_model] def redRightLanePair (doesNotObstruct sameLane : Fact) (display : LaneDisplay) : Fact :=
  let right := RoadTrafficSignal.circularRedRightException .yes doesNotObstruct (.red .circular)
  right.both (sameLane.both (laneResponse display .unknown).2)

theorem red_lane_pair_iff (clear same : Fact) (display : LaneDisplay) :
    redRightLanePair clear same display = .yes ↔ clear = .yes ∧ same = .yes ∧
      (display = .redCross ∨ display = .redArrow) := by
  cases display <;> cases clear <;> cases same <;> decide

theorem signal_pair_controls :
    centreWaitPair .yes .yes = .yes ∧ centreWaitPair .yes .no = .no ∧
    centreWaitPair .yes .unknown = .unknown ∧
    redRightLanePair .yes .yes .redCross = .yes ∧
    redRightLanePair .yes .no .redCross = .no ∧
    redRightLanePair .yes .unknown .redArrow = .unknown := by decide

/-- Art. 72 chapeau. Art. 73 animal carts have their own age rule.
A negative result here concerns Art. 72 alone. -/
@[legal_model] def riderAge72 (onRoad : Fact) (v : Vehicle) (years : Option Nat) : Fact :=
  match v with
  | .animalCart | .handcart => .no
  | _ => onRoad.both (underAge v years)

@[legal_model] def riderDuty72 (onRoad : Fact) (v : Vehicle) (turn passing : Fact) (r : RiderRule) : Fact :=
  onRoad.both (riderRuleApplies v turn passing r)

theorem rider_age_scope (road : Fact) (v : Vehicle) (y : Nat) :
    riderAge72 road v (some y) = .yes ↔ road = .yes ∧
      (((v = .bicycle ∨ v = .tricycle) ∧ y < 12) ∨
       ((v = .eBike ∨ v = .motorWheelchair) ∧ y < 16)) := by
  cases v <;> simp [riderAge72, bothYes, underAge, RoadTrafficNonMotorUse.minimumAge]

theorem rider_scope (road : Fact) (v : Vehicle) (t p : Fact) (r : RiderRule) :
    (riderDuty72 road v t p r = .yes ↔
      road = .yes ∧ riderRuleApplies v t p r = .yes) ∧
    riderDuty72 .no v t p r = .no := by
  exact ⟨bothYes _ _, rfl⟩

theorem rider_controls :
    riderAge72 .yes .bicycle (some 11) = .yes ∧
    riderAge72 .no .bicycle (some 11) = .no ∧
    riderAge72 .unknown .eBike (some 15) = .unknown ∧
    riderAge72 .yes .animalCart (some 15) = .no ∧
    underAge .animalCart (some 15) = .yes ∧
    riderDuty72 .yes .bicycle .yes .no .handSignalBeforeTurn = .yes ∧
    riderDuty72 .no .bicycle .yes .no .handSignalBeforeTurn = .no := by decide

/-- Under each control regime, compare two users turning left. The centre
rules name different vehicle classes, so they do not demand incompatible
positions from one vehicle. Sign control does not change these duties. -/
theorem centre_sides (motor : RoadTrafficJunction.JunctionFacts)
    (cycle : RoadTrafficNonMotorJunction.JunctionFacts) (sign : RoadTrafficJunction.DeviceStatus) :
    let lit : RoadTrafficJunction.ControlFacts := ⟨.controls, .no, sign, .no⟩
    let unlit : RoadTrafficJunction.ControlFacts := ⟨.absent, .no, sign, .no⟩
    let m := { motor with movement := .left }
    let n := { cycle with movement := .left }
    RoadTrafficJunction.assess { m with control := lit }
      (.under51 .turnLeftOfJunctionCentre) = .applies ∧
    RoadTrafficNonMotorJunction.assess lit n
      (.under68 .turnRightOfCentreWhenTurningLeft) = .applies ∧
    RoadTrafficJunction.assess { m with control := unlit }
      (.inheritedBy52 .turnLeftOfJunctionCentre) = .applies ∧
    RoadTrafficNonMotorJunction.assess unlit n
      (.inheritedBy69 .turnRightOfCentreWhenTurningLeft) = .applies := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 71(1). Height in millimetres, with zero lateral and longitudinal
excess to isolate each class limit. -/
theorem cargo_class_limits (v : Vehicle) (height : Nat) :
    RoadTrafficNonMotorUse.cargoViolation v
      ⟨some height, some 0, some 0, some 0, some 0, some 0⟩ = .yes ↔
      (match v with
       | .bicycle | .eBike | .motorWheelchair => 1500
       | .tricycle | .handcart => 2000
       | .animalCart => 2500) < height := by
  cases v <;> simp [RoadTrafficNonMotorUse.cargoViolation, RoadTrafficNonMotorUse.exceeds]
    <;> split <;> simp_all [Fact.either, Fact.both, Fact.negate]

/-- Article 77. Under the motor passenger role, lane, motion and vehicle
class independently gate prohibitions. The door rule has no motion gate. -/
theorem passenger_gates (c : Context) :
    prohibited c .hailMotorVehicle = c.inMotorLane ∧
    prohibited c .boardOrExitOnLeft = c.inMotorLane ∧
    prohibited c .impedeOthersWithDoor = .yes ∧
    prohibited c .interfereWithDriving = c.motorVehicleMoving ∧
    prohibited c .extendBodyOutside = c.motorVehicleMoving ∧
    prohibited c .jumpOff = c.motorVehicleMoving ∧
    prohibited c .rideOtherThanFacingForward = c.twoWheeledMotorcycle := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Expected item numbers are independent of each dynamic path selector.
Both the directly applied and inherited forms must select the same item. -/
@[legal_auxiliary "验证机动车第51/52条动态项号路径一致性"] theorem motor_dynamic_paths (d : RoadTrafficJunction.Item51Duty) :
    let expected := match d with
      | .yieldToMotorVehicleInRoundabout => [1, 2]
      | .turnLeftOfJunctionCentre | .useTurnSignalWhenTurningLeft
      | .useLowBeamsWhenTurningLeftAtNight => [1, 3]
    (RoadTrafficJunction.Rule.under51 d).citation.map (·.path) = some expected ∧
    (RoadTrafficJunction.Rule.inheritedBy52 d).citation.map (·.path) = some expected := by
  cases d <;> decide +kernel

@[legal_auxiliary "验证非机动车第68/69条动态项号路径一致性"] theorem cycle_dynamic_paths (d : RoadTrafficNonMotorJunction.SharedDuty) :
    let expected := match d with
      | .yieldToStraightVehicle | .yieldToPedestrian => [1, 1]
      | .doNotEnterCongestedJunction => [1, 2]
      | .turnRightOfCentreWhenTurningLeft => [1, 3]
    (RoadTrafficNonMotorJunction.Rule.under68 d).citation.map (·.path) = some expected ∧
    (RoadTrafficNonMotorJunction.Rule.inheritedBy69 d).citation.map (·.path) = some expected := by
  cases d <;> decide +kernel

open Generated

@[legal_auxiliary "验证实施条例第72条动态项号路径一致性"] theorem rider_dynamic_paths (r : RiderRule) :
    let expected := match r with
      | .noDrunkDriving => 3
      | .slowBeforeTurn | .handSignalBeforeTurn | .noAbruptTurn | .noImpedimentOvertaking => 4
      | .noTow | .noClinging | .noBeingTowed | .noBothHandsOff | .noHoldingObjects => 5
      | .noSupportingEachOtherAbreast | .noChasing | .noWeavingRace => 6
      | .noUnicycle | .noMultiRiderBicycle => 7
      | .lowerLimbDisabilityRequired => 8
      | .noAddedPower => 9
      | .noLearning => 10
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_72 [1, r.item]).map
      (·.path) = some [1, expected] := by
  cases r <;> decide

@[legal_auxiliary "验证路口与非机动车复核条文定位路径可解析"] theorem review_citations :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_38 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_38 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_39 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_40 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_51 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_52 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_68 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_69 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_71 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_72 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_74 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_77 [1]).isSome = true := by decide

/-- Regulation 39. One pedestrian at the governed crosswalk. Evaluate
each option separately. No priority choice between continuation and waiting. -/
theorem crosswalk_complete (entered : Fact) :
    pedestrianResponse .green entered = ⟨.no,.yes,.no,.no⟩ ∧
    pedestrianResponse .red entered = ⟨entered.negate,.no,entered,entered⟩ ∧
    (pedestrianResponse .unknown entered).greenPassage = .unknown ∧
    (pedestrianResponse .unknown entered).mayContinueOnRed ≠ .yes ∧
    (pedestrianResponse .unknown entered).mayWaitAtCentreOnRed ≠ .yes := by
  cases entered <;> decide

/-- Regulation 40. Both aspects are scoped to the vehicle's own lane. -/
@[legal_model] def lane40 (same : Fact) (lamp : LaneDisplay) (direction : Fact) : Fact × Fact :=
  let (permit, forbid) := laneResponse lamp direction
  (same.both permit, same.both forbid)

theorem lane_complete (s : Fact) (l : LaneDisplay) (d : Fact) :
    ((lane40 s l d).1 = .yes ↔ s = .yes ∧ l = .greenArrow ∧ d = .yes) ∧
    ((lane40 s l d).2 = .yes ↔ s = .yes ∧ (l = .redCross ∨ l = .redArrow)) := by
  cases s <;> cases l <;> cases d <;> decide

theorem lane_controls (d : Fact) (l : LaneDisplay) :
    lane40 .no l d = (.no,.no) ∧ lane40 .unknown .redArrow d = (.no,.unknown) ∧
    lane40 .yes .greenArrow .unknown = (.unknown,.no) ∧
    lane40 .yes .unknown .yes = (.unknown,.unknown) := by
  cases l <;> cases d <;> decide

@[legal_source] def sourceReg38 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 38, "1-3"⟩
  quotation := "机动车信号灯和非机动车信号灯表示：(一)绿灯亮时，准许车辆通行，但转弯的车辆不得妨碍被放行的直行车辆、行人通行；(二)黄灯亮时，已越过停止线的车辆可以继续通行；(三)红灯亮时，禁止车辆通行。在未设置非机动车信号灯和人行横道信号灯的路口，非机动车和行人应当按照机动车信号灯的表示通行。红灯亮时，右转弯的车辆在不妨碍被放行的车辆、行人通行的情况下，可以通行。"

@[legal_source] def sourceReg39 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 39, "1"⟩
  quotation := "人行横道信号灯表示：(一)绿灯亮时，准许行人通过人行横道；(二)红灯亮时，禁止行人进入人行横道，但是已经进入人行横道的，可以继续通过或者在道路中心线处停留等候。"

@[legal_source] def sourceReg40 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 40, "1"⟩
  quotation := "车道信号灯表示：(一)绿色箭头灯亮时，准许本车道车辆按指示方向通行；(二)红色叉形灯或者箭头灯亮时，禁止本车道车辆通行。"

@[legal_source] def sourceReg72 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 72, "1"⟩
  quotation := "在道路上驾驶自行车、三轮车、电动自行车、残疾人机动轮椅车应当遵守下列规定：(一)驾驶自行车、三轮车必须年满12周岁；(二)驾驶电动自行车和残疾人机动轮椅车必须年满16周岁；(三)不得醉酒驾驶；(四)转弯前应当减速慢行，伸手示意，不得突然猛拐，超越前车时不得妨碍被超越的车辆行驶；(五)不得牵引、攀扶车辆或者被其他车辆牵引，不得双手离把或者手中持物；(六)不得扶身并行、互相追逐或者曲折竞驶；(七)不得在道路上骑独轮自行车或者2人以上骑行的自行车；(八)非下肢残疾的人不得驾驶残疾人机动轮椅车；(九)自行车、三轮车不得加装动力装置；(十)不得在道路上学习驾驶非机动车。"

@[legal_source] def sourceReg74 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 74, "1"⟩
  quotation := "行人不得有下列行为：(一)在道路上使用滑板、旱冰鞋等滑行工具；(二)在车行道内坐卧、停留、嬉闹；(三)追车、抛物击车等妨碍道路交通安全的行为。"

@[legal_model] def reg38FallbackBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Assessment) ×
      (Fact → Fact → Fact → Fact → Option Colour → Option Meaning) ×
      (SignalIndication → RoadTrafficSignal.ApproachPosition → Fact → Assessment) ×
      (SignalIndication → Movement → Fact → Fact → Assessment × Assessment)) :=
  ⟨{ source := sourceReg38
     methods := [.literal]
     conclusion := "实施条例第38条规定机动车信号灯与非机动车信号灯三色表示及未设专用灯时的机动车信号灯兜底适用。"
     scopeNote := "第38条第2款兜底仅在未设非机动车灯且未设人行横道灯且机动车灯支配该进口时触发。"
     externalFacts := ["专用灯设置现状、机动车灯支配性、交警现场指挥、灯色与越线位置。"] },
   (motorFallback, pedestrianMotorDuty, pedestrianEntry, nonMotorYellow, nonMotorGreen)⟩

@[legal_model] def signalPairBinding :
    LegalModel ((Fact → Fact → Fact) × (Fact → Fact → LaneDisplay → Fact) ×
      (Fact → LaneDisplay → Fact → Fact × Fact)) :=
  ⟨{ source := sourceReg40
     supporting :=
       [⟨sourceReg38, .relatedProvision, "圆饼红灯不妨碍通行右转许可"⟩,
        ⟨sourceReg39, .relatedProvision, "红灯已入人行横道可在道路中心线停留等候"⟩,
        ⟨sourceReg74, .relatedProvision, "车行道内停留禁止条款广义对照"⟩]
     methods := [.literal]
     conclusion := "检验红灯道路中心线等候与车行道停留条款的字面并行触发，以及圆饼红灯右转许可与本车道红灯禁止信号的并行触发。"
     scopeNote := "并行触发仅报告两项字面条件同时成立，不裁决优先效力。"
     externalFacts := ["行人进入状态与中心线属性、右转妨碍事实、本车道归属与车道信号灯显示。"] },
   (centreWaitPair, redRightLanePair, lane40)⟩

@[legal_model] def reg72ScopeBinding :
    LegalModel ((Fact → Vehicle → Option Nat → Fact) ×
      (Fact → Vehicle → Fact → Fact → RiderRule → Fact)) :=
  ⟨{ source := sourceReg72
     methods := [.literal]
     conclusion := "按实施条例第72条导语的“在道路上”前提限定四类非机动车驾驶年龄与行为规则适用。"
     scopeNote := "畜力车年龄规则归实施条例第73条，不在此重复归入。"
     externalFacts := ["是否在道路上行驶、非机动车类别、驾驶人年龄与转弯超车状态。"] },
   (riderAge72, riderDuty72)⟩

end CnLaw.Semantics.RoadTrafficJunctionReview
