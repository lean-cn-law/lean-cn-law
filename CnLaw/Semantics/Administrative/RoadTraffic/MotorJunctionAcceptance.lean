import CnLaw.Semantics.Administrative.RoadTraffic.JunctionReview
import CnLaw.Kernel.LegalModel.Attributes

/-! Regulations 38, 51 and 52. The same junction and movement are used
throughout each comparison. A duty trigger is independent of permission
to proceed. Scope variants do not select a legally binding priority. -/
namespace CnLaw.Semantics.RoadTrafficMotorJunctionAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction
open RoadTrafficSignal (SignalFacts ApproachPosition circularRedRightException)

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothY (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "交警指挥优先门控引理"] private theorem applies (t o : Fact) :
    assessWithOfficer t o = .applies ↔ t = .yes ∧ o = .no := by
  cases t <;> cases o <;> decide

/-- Art. 38(1)(1) and 51(4). Non-obstruction is tested for a released
straight-moving vehicle or pedestrian, independent of arrow presence. -/
theorem green_release (f : SignalFacts) :
    let j := f.junction
    (RoadTrafficSignal.assess f .greenPermission = .applies ↔
      j.control.lightsControl = .yes ∧ j.signalIndication = .green ∧ j.control.officerDirectsHere = .no) ∧
    (RoadTrafficSignal.assess f .proceedInOrderOnRelease = .applies ↔
      RoadTrafficSignal.assess f .greenPermission = .applies) ∧
    (assess j .greenSignalDoNotObstructReleasedTraffic = .applies ↔
      RoadTrafficSignal.assess f .greenPermission = .applies ∧
        j.movement.isTurn = .yes ∧ j.releasedStraightVehicleOrPedestrian = .yes) := by
  let release : SignalIndication → Fact := fun i => match i with
    | .green => .yes
    | .other | .unknown => .unknown
    | _ => .no
  have eq (i : SignalIndication) : release i = .yes ↔ i.isGreen = .yes := by cases i <;> simp [release, SignalIndication.isGreen]
  have green (i : SignalIndication) : i.isGreen = .yes ↔ i = .green := by cases i <;> simp [SignalIndication.isGreen]
  let j := f.junction
  let test := fun (t : Fact) => assessWithOfficer (j.control.lightsControl.both t) j.control.officerDirectsHere
  have g : RoadTrafficSignal.assess f .greenPermission = test j.signalIndication.isGreen := rfl
  have r : RoadTrafficSignal.assess f .proceedInOrderOnRelease = test (release j.signalIndication) := rfl
  have d : assess j .greenSignalDoNotObstructReleasedTraffic =
      test (j.signalIndication.isGreen.both (j.movement.isTurn.both j.releasedStraightVehicleOrPedestrian)) := rfl
  dsimp only
  rw [g, r, d]
  simp only [test, applies, bothY, eq, green, j, and_assoc, and_comm, and_left_comm, and_self]

/-- A circular red with a clear right turn differs from a governing red
direction arrow. The same stop test is used for the non-motor vehicle. -/
theorem red_right (m : Movement) (clear : Fact) (k : RedSignalKind) :
    (circularRedRightException m.isRight clear (.red k) = .yes ↔
      k = .circular ∧ m = .right ∧ clear = .yes) ∧
    RoadTrafficNonMotorJunction.stopSignalFromIndication m clear (.red k) =
      (circularRedRightException m.isRight clear (.red k)).negate := by
  cases m <;> cases clear <;> cases k <;> decide

/-- Items 51(1), (5), (6). Separate the ongoing stop location from the
observed position at the onset of a yellow signal. -/
theorem guide_and_queue (f : SignalFacts) :
    let j := f.junction
    (RoadTrafficSignal.assess f .enterGuideLaneForIntendedMovement = .applies ↔
      j.control.lightsControl = .yes ∧ f.guideLanePresent = .yes ∧
        j.movement ≠ .unknown ∧ j.control.officerDirectsHere = .no) ∧
    (RoadTrafficSignal.assess f .waitBehindLeadVehicleOnRightTurn = .applies ↔
      j.control.lightsControl = .yes ∧ j.movement = .right ∧
        f.leadVehicleWaitingInSameLane = .yes ∧ j.control.officerDirectsHere = .no) := by
  let j := f.junction
  let test := fun (t : Fact) => assessWithOfficer (j.control.lightsControl.both t) j.control.officerDirectsHere
  have a : RoadTrafficSignal.assess f .enterGuideLaneForIntendedMovement =
      test (f.guideLanePresent.both (if j.movement == .unknown then .unknown else .yes)) := rfl
  have b : RoadTrafficSignal.assess f .waitBehindLeadVehicleOnRightTurn =
      test (j.movement.isRight.both f.leadVehicleWaitingInSameLane) := rfl
  have hr (m : Movement) : m.isRight = .yes ↔ m = .right := by cases m <;> decide
  dsimp only
  rw [a,b]
  simp [test, applies, bothY, hr, j, and_assoc]

/-- Explicit stop-signal classification for 51(5), including externally
identified stop indications outside the three steady colours. -/
@[legal_model] def stopLocations (stop : Fact) (position : ApproachPosition) :=
  (stop.both position.needsStopOutsideLine, stop.both position.needsStopOutsideJunction)

theorem stop_locations (s : Fact) (p : ApproachPosition) :
    ((stopLocations s p).1 = .yes ↔ s = .yes ∧ p = .beforeStopLine) ∧
    ((stopLocations s p).2 = .yes ↔ s = .yes ∧ p = .outsideJunctionWithoutStopLine) := by
  cases s <;> cases p <;> decide

@[legal_auxiliary "实施条例第51条第3项转向灯与夜间近光灯适用范围解释变体选择器"] inductive LightingScope where
  | leftOnly | allTurns | allNight

/-- 51(3), including its incorporation into 52, after fixing the regime.
The pair is (indicator, low beam). An independent rule such as 57 may apply. -/
@[legal_model] def lighting51 (reading : LightingScope) (m : Movement) (night : Fact) : Fact × Fact :=
  match reading with
  | .leftOnly => (m.isLeft, m.isLeft.both night)
  | .allTurns => (m.isTurn, m.isTurn.both night)
  | .allNight => (m.isTurn, night)

theorem lighting_scope (m : Movement) (n : Fact) :
    ((lighting51 .allTurns m n).1 = .yes ∧ (lighting51 .leftOnly m n).1 = .no ↔ m = .right) ∧
    ((lighting51 .allNight m n).2 = .yes ∧ (lighting51 .allTurns m n).2 = .no ↔
      n = .yes ∧ (m = .straight ∨ m = .other)) := by
  cases m <;> cases n <;> decide

/-- Scope sensitivity only. The second sentence of 51(7) may share the
first sentence's no-direction-light qualifier or stand independently. -/
@[legal_model] def opposing51 (independent : Bool) (j : JunctionFacts) :=
  let gate := if independent then Fact.yes else j.directionIndicatorStatus.negate
  assessWithOfficer (j.control.lightsControl.both (gate.both j.rightTurnAndOpposingLeft))
    j.control.officerDirectsHere

theorem opposing_scope (j : JunctionFacts) (independent : Bool) :
    opposing51 independent j = .applies ↔ j.control.lightsControl = .yes ∧
      (independent = true ∨ j.directionIndicatorStatus = .no) ∧
      j.movement.isRight = .yes ∧ j.opposingVehicleTurnsLeft = .yes ∧
      j.control.officerDirectsHere = .no := by
  have h (x : Fact) : x.negate = .yes ↔ x = .no := by cases x <;> decide
  cases independent <;> simp [opposing51, JunctionFacts.rightTurnAndOpposingLeft, applies, bothY, h, and_assoc]

theorem yielding51 (j : JunctionFacts) :
    let gate := j.control.lightsControl = .yes ∧ j.directionIndicatorStatus = .no ∧
      j.movement.isTurn = .yes ∧ j.control.officerDirectsHere = .no
    (assess j .signalJunctionYieldToStraightVehicle = .applies ↔ gate ∧ j.straightVehicleEncountered = .yes) ∧
    (assess j .signalJunctionYieldToPedestrian = .applies ↔ gate ∧ j.pedestrianEncountered = .yes) := by
  let test := fun (x : Fact) => assessWithOfficer (j.control.lightsControl.both
    (j.directionIndicatorStatus.negate.both (j.movement.isTurn.both x))) j.control.officerDirectsHere
  have a : assess j .signalJunctionYieldToStraightVehicle = test j.straightVehicleEncountered := rfl
  have b : assess j .signalJunctionYieldToPedestrian = test j.pedestrianEncountered := rfl
  have h (x : Fact) : x.negate = .yes ↔ x = .no := by cases x <;> decide
  rw [a,b]
  simp only [test, applies, bothY, h, and_comm, and_left_comm, and_self]

/-- Article 52 scope. Flash-only classification is left for review. -/
theorem gate52 (c : ControlFacts) :
    noLightOrOfficerGate c = .yes ↔ c.lightsControl = .no ∧
      c.officerDirectsHere = .no ∧ c.flashingWarningSignalPresent = .no := by
  unfold noLightOrOfficerGate
  cases c.lightsControl <;> cases c.officerDirectsHere <;> cases c.flashingWarningSignalPresent <;> decide

theorem direct52 (j : JunctionFacts) :
    let c := j.control
    let active := noLightOrOfficerGate c = .yes
    let signs := c.signsOrMarkingsControl
    (assess j .yieldToPriorityPartyUnderSignControl = .applies ↔
      active ∧ signs = .yes ∧ j.priorityPartyUnderSignControl = .yes) ∧
    (assess j .stopAndLookBeforeEntry = .applies ↔ active ∧ signs = .no) ∧
    (assess j .yieldToVehicleFromRightRoad = .applies ↔
      active ∧ signs = .no ∧ j.vehicleApproachesFromRightRoad = .yes) ∧
    (assess j .noLightOrOfficerYieldToStraightVehicle = .applies ↔
      active ∧ j.movement.isTurn = .yes ∧ j.straightVehicleEncountered = .yes) ∧
    (assess j .rightTurnYieldToOpposingLeft = .applies ↔
      active ∧ j.movement.isRight = .yes ∧ j.opposingVehicleTurnsLeft = .yes) := by
  let c := j.control
  let g := noLightOrOfficerGate c
  let s := c.signsOrMarkingsControl
  let t := fun x => assessWithOfficer x c.officerDirectsHere
  have a : assess j .yieldToPriorityPartyUnderSignControl =
      t (g.both (s.both j.priorityPartyUnderSignControl)) := rfl
  have b : assess j .stopAndLookBeforeEntry = t (g.both s.negate) := rfl
  have d : assess j .yieldToVehicleFromRightRoad =
      t ((g.both s.negate).both j.vehicleApproachesFromRightRoad) := rfl
  have e : assess j .noLightOrOfficerYieldToStraightVehicle =
      t (g.both (j.movement.isTurn.both j.straightVehicleEncountered)) := rfl
  have f : assess j .rightTurnYieldToOpposingLeft =
      t (g.both (j.movement.isRight.both j.opposingVehicleTurnsLeft)) := rfl
  have h (x : Fact) : x.negate = .yes ↔ x = .no := by cases x <;> decide
  have app (x : Fact) : t (g.both x) = .applies ↔ g = .yes ∧ x = .yes := by
    dsimp only [t]
    rw [applies, bothY]
    exact ⟨And.left, fun h => ⟨h, ((gate52 c).mp h.1).2.1⟩⟩
  have assoc (x y z : Fact) : (x.both y).both z = x.both (y.both z) := by
    cases x <;> cases y <;> cases z <;> decide
  rw [a,b,d,e,f,assoc g]
  simp only [app, bothY, h, g, s, c, and_self]

/-- A clear right turn on circular red and the duty to wait in a queue
can be triggered together. The model does not infer permission to bypass. -/
@[legal_model] def rightQueue (f : SignalFacts) (clear lead : Fact) :=
  let c : ControlFacts := ⟨.controls,.no,.absent,.no⟩
  let j := { f.junction with control := c, movement := .right, signalIndication := .red .circular }
  let s := { f with junction := j, leadVehicleWaitingInSameLane := lead, rightTurnDoesNotObstructReleasedTraffic := clear }
  (RoadTrafficSignal.assess s .redRightPermission, RoadTrafficSignal.assess s .waitBehindLeadVehicleOnRightTurn)

theorem right_queue_iff (f : SignalFacts) (clear lead : Fact) :
    rightQueue f clear lead = (.applies,.applies) ↔ clear = .yes ∧ lead = .yes := by
  change (assessWithOfficer (Fact.yes.both (Fact.yes.both clear)) .no,
    assessWithOfficer (Fact.yes.both (Fact.yes.both lead)) .no) = (.applies,.applies) ↔ _
  cases clear <;> cases lead <;> decide

/-- Art. 51(3) and its incorporation when light control is absent.
All lighting readings agree for the express left-turn case. -/
theorem left_lighting (j : JunctionFacts) (n : Fact) (signs : DeviceStatus) (reading : LightingScope) :
    let lit := { j with control := ⟨.controls,.no,signs,.no⟩, movement := .left, night := n }
    let unlit := { lit with control := ⟨.absent,.no,signs,.no⟩ }
    lighting51 reading .left n = (.yes,n) ∧
    assess lit (.under51 .useTurnSignalWhenTurningLeft) = .applies ∧
    assess unlit (.inheritedBy52 .useTurnSignalWhenTurningLeft) = .applies ∧
    assess lit (.under51 .useLowBeamsWhenTurningLeftAtNight) = assessWithOfficer n .no ∧
    assess unlit (.inheritedBy52 .useLowBeamsWhenTurningLeftAtNight) = assessWithOfficer n .no := by
  cases reading <;> cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem junction_controls :
    lighting51 .allTurns .unknown .yes = (.unknown,.unknown) ∧
    lighting51 .allNight .unknown .yes = (.unknown,.yes) ∧
    stopLocations .yes .unknown = (.unknown,.unknown) ∧
    stopLocations .yes .outsideJunctionWithoutStopLine = (.no,.yes) ∧
    stopLocations .yes .beforeStopLine = (.yes,.no) ∧
    noLightOrOfficerGate ⟨.absent,.no,.absent,.yes⟩ = .unknown ∧
    noLightOrOfficerGate ⟨.absent,.yes,.absent,.no⟩ = .no ∧
    circularRedRightException .yes .unknown (.red .circular) = .unknown ∧
    circularRedRightException .yes .yes (.red .directionalStop) = .no := by decide

@[legal_source] def sourceReg38 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 38, "1-3"⟩
  quotation := "机动车信号灯和非机动车信号灯表示：(一)绿灯亮时，准许车辆通行，但转弯的车辆不得妨碍被放行的直行车辆、行人通行；(二)黄灯亮时，已越过停止线的车辆可以继续通行；(三)红灯亮时，禁止车辆通行。在未设置非机动车信号灯和人行横道信号灯的路口，非机动车和行人应当按照机动车信号灯的表示通行。红灯亮时，右转弯的车辆在不妨碍被放行的车辆、行人通行的情况下，可以通行。"

@[legal_source] def sourceReg51 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 51, "1"⟩
  quotation := "机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：(一)在划有导向车道的路口，按所需行进方向驶入导向车道；(二)准备进入环形路口的让已在路口内的机动车先行；(三)向左转弯时，靠路口中心点左侧转弯。转弯时开启转向灯，夜间行驶开启近光灯；(四)遇放行信号时，依次通过；(五)遇停止信号时，依次停在停止线以外。没有停止线的，停在路口以外；(六)向右转弯遇有同车道前车正在等候放行信号时，依次停车等候；(七)在没有方向指示信号灯的交叉路口，转弯的机动车让直行的车辆、行人先行。相对方向行驶的右转弯机动车让左转弯车辆先行。"

@[legal_source] def sourceReg52 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 52, "1"⟩
  quotation := "机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第五十一条第(二)项、第(三)项的规定外，还应当遵守下列规定：(一)有交通标志、标线控制的，让优先通行的一方先行；(二)没有交通标志、标线控制的，在进入路口前停车瞭望，让右方道路的来车先行；(三)转弯的机动车让直行的车辆先行；(四)相对方向行驶的右转弯的机动车让左转弯的车辆先行。"

@[legal_model] def motorJunctionAcceptanceBinding :
    LegalModel ((Fact → ApproachPosition → Fact × Fact) ×
      (LightingScope → Movement → Fact → Fact × Fact) ×
      (Bool → JunctionFacts → Assessment) ×
      (SignalFacts → Fact → Fact → Assessment × Assessment)) :=
  ⟨{ source := sourceReg51
     supporting :=
       [⟨sourceReg38, .relatedProvision, "绿灯放行与圆饼红灯不妨碍通行右转许可"⟩,
        ⟨sourceReg52, .relatedProvision, "无信号灯无交警指挥路口继承与特别让行规则"⟩]
     methods := [.literal]
     conclusion := "验收实施条例第38、51、52条机动车通过有灯控与无灯控路口的停车位置、灯光范围解释变体、相对方向右让左敏感性及红灯右转排队并行触发。"
     scopeNote := "范围解释变体仅刻画字面差异输入，不选定唯一有拘束力的解释方案。"
     externalFacts := ["灯控与交警状态、转向方向、夜间状态、方向指示灯、同车道前车等候及右转妨碍事实。"] },
   (stopLocations, lighting51, opposing51, rightQueue)⟩

end CnLaw.Semantics.RoadTrafficMotorJunctionAcceptance
