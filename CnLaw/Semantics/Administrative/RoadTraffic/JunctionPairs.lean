import CnLaw.Semantics.Administrative.RoadTraffic.NonMotorJunction

/-! Two vehicle roles at the same junction, with an optional shared pedestrian.
The pair shares junction-wide observations and relative approach geometry.
Control and indications can differ by approach. An observation of one approach
does not establish absence of control across the junction. -/

namespace CnLaw.Semantics.RoadTrafficJunctionPairs

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction (ControlFacts DeviceStatus Movement Assessment assessWithOfficer)

@[legal_model] structure PedestrianFacts where
  inNonMotorPath : Fact
  motorEncountersPedestrian : Fact
  motorPassingCrosswalk : Fact
  crossingThatCrosswalk : Fact
  crossingRoad : Fact
  /-- Road-level absence of traffic signals for Art. 47(2).
  Check the full assessed road, including other approaches on that road.
  Includes lights, signs, markings and police directions under Law Art. 25. -/
  roadWithoutTrafficSignals : Fact

@[legal_model, legal_non_action] inductive PedestrianRule where
  | slowAtCrosswalk
  | stopAndYieldAtCrosswalk
  | avoidPedestrianOnRoadWithoutTrafficSignals
  deriving DecidableEq, Repr

@[legal_model] def PedestrianRule.citation : PedestrianRule → Option TextPosition
  | .slowAtCrosswalk | .stopAndYieldAtCrosswalk =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_47 [1]
  | .avoidPedestrianOnRoadWithoutTrafficSignals =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_47 [2]

@[legal_auxiliary "汇总路口设施与交警存在状态的纯辅助函数"]
private def signalsPresent (c : ControlFacts) : Fact :=
  c.signalLights.present.either (c.signsOrMarkings.present.either
    (c.officerDirectsHere.either c.flashingWarningSignalPresent))

@[legal_auxiliary "当检测到同路段存在信号设施时将无信号假设降为未知的防矛盾辅助函数"]
private def PedestrianFacts.checkRoadSignals (p : PedestrianFacts) (present : Fact) :
    PedestrianFacts :=
  if p.roadWithoutTrafficSignals == .yes && present == .yes then
    { p with roadWithoutTrafficSignals := .unknown }
  else p

@[legal_model] def assessPedestrian (p : PedestrianFacts) (control : ControlFacts)
    (rule : PedestrianRule) : Assessment :=
  let trigger := match rule with
    | .slowAtCrosswalk => p.motorPassingCrosswalk
    | .stopAndYieldAtCrosswalk => p.motorPassingCrosswalk.both p.crossingThatCrosswalk
    | .avoidPedestrianOnRoadWithoutTrafficSignals =>
      let checked := p.checkRoadSignals (signalsPresent control)
      checked.roadWithoutTrafficSignals.both (p.crossingRoad.both p.motorEncountersPedestrian)
  assessWithOfficer trigger control.officerDirectsHere

@[legal_auxiliary "成对主体相对来向的纯几何位置枚举"]
inductive RelativeApproach where
  | nonMotorOnMotorRight
  | nonMotorOnMotorLeft
  | opposing
  | other
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "比对实际相对来向与期望来向的三值匹配纯辅助函数"]
private def RelativeApproach.matches (actual expected : RelativeApproach) : Fact :=
  if actual == .unknown then .unknown else if actual == expected then .yes else .no

@[legal_auxiliary "判断运动方向是否为直行的纯辅助函数"]
private def isStraight : Movement → Fact
  | .straight => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_auxiliary "路口单一控制与分来向控制输入结构（统一 vs 分来向观测）"]
inductive ApproachControls where
  /-- The existing scene records one control regime for the whole junction. -/
  | uniform
  /-- The motor record supplies its approach. Record the non-motor approach
  and the aggregate of any remaining approaches separately. Use unknown for
  observations missing from that aggregate. Fields describe the covered approaches. -/
  | separate (nonMotor otherApproaches : ControlFacts)

@[legal_auxiliary "合并两来向设施状态的纯辅助函数"]
private def combineDevices (a b : DeviceStatus) : DeviceStatus :=
  match a.controlling.either b.controlling, a.present.either b.present with
  | .yes, _ => .controls
  | .no, .no => .absent
  | .no, .yes => .presentWithoutControl
  | .unknown, .yes => .presentControlUnknown
  | _, _ => .unknown

@[legal_auxiliary "合并两来向综合控制状态的纯辅助函数"]
private def combineControls (a b : ControlFacts) : ControlFacts :=
  { signalLights := combineDevices a.signalLights b.signalLights
    officerDirectsHere := a.officerDirectsHere.either b.officerDirectsHere
    signsOrMarkings := combineDevices a.signsOrMarkings b.signsOrMarkings
    flashingWarningSignalPresent := a.flashingWarningSignalPresent.either b.flashingWarningSignalPresent }

/-- Where other approaches have steady controls, the text does not establish
how all non-phase duties extend to a movement with no local steady control.
A known non-governing indication still cannot trigger a phase duty. -/
@[legal_model] private def signalRuleControl (nearby whole : ControlFacts) : ControlFacts :=
  if nearby.lightsControl == .no && whole.lightsControl != .no then
    { nearby with signalLights := .unknown }
  else nearby

/-- Arts. 52 and 69 require a junction-wide classification for lights and
police. Known sign control on the assessed approach remains effective.
Where only other approaches have sign control, the sense of “with/without
sign control” for the assessed movement remains unresolved. -/
@[legal_model] private def uncontrolledRuleControl (nearby whole : ControlFacts) : ControlFacts :=
  if nearby.signsOrMarkingsControl == .no && whole.signsOrMarkingsControl != .no then
    { whole with signsOrMarkings := .presentControlUnknown }
  else { whole with signsOrMarkings := nearby.signsOrMarkings }

@[legal_model] structure Scene where
  motor : RoadTrafficSignal.SignalFacts
  nonMotor : RoadTrafficNonMotorJunction.JunctionFacts
  pedestrian : PedestrianFacts
  approach : RelativeApproach
  approachControls : ApproachControls := .uniform
  /-- Whether the non-motor approach lies on the road assessed under Art. 47(2). -/
  nonMotorApproachOnMotorRoad : Fact := .unknown

@[legal_model] def Scene.nonMotorControl (s : Scene) : ControlFacts :=
  match s.approachControls with
  | .uniform => s.motor.junction.control
  | .separate nonMotor _ => nonMotor

@[legal_model] def Scene.junctionControl (s : Scene) : ControlFacts :=
  let motor := s.motor.junction.control
  match s.approachControls with
  | .uniform => motor
  | .separate nonMotor others => combineControls (combineControls motor nonMotor) others

@[legal_model] def Scene.motorForPair (s : Scene) : RoadTrafficSignal.SignalFacts :=
  let j := s.motor.junction
  { s.motor with junction := {
      j with
      straightVehicleEncountered := isStraight s.nonMotor.movement
      pedestrianEncountered := s.pedestrian.motorEncountersPedestrian
      vehicleApproachesFromRightRoad := s.approach.matches .nonMotorOnMotorRight
      opposingVehicleTurnsLeft := (s.approach.matches .opposing).both s.nonMotor.movement.isLeft } }

@[legal_model] def Scene.nonMotorForPair (s : Scene) : RoadTrafficNonMotorJunction.JunctionFacts :=
  { s.nonMotor with
    straightVehicleEncountered := isStraight s.motor.junction.movement
    pedestrianEncountered := s.pedestrian.inNonMotorPath
    vehicleApproachesFromRightRoad := s.approach.matches .nonMotorOnMotorLeft
    opposingVehicleTurnsLeft := (s.approach.matches .opposing).both s.motor.junction.movement.isLeft }

@[legal_model] def Scene.assessMotor (s : Scene) (rule : RoadTrafficJunction.Rule) : Assessment :=
  let j := s.motorForPair.junction
  let control := match rule with
    | .followJunctionControl => j.control
    | .slowAtJunctionWithoutDevicesOrOfficer | .yieldToPedestrianAtJunctionWithoutDevicesOrOfficer |
      .yieldToPriorityVehicleAtJunctionWithoutDevicesOrOfficer => s.junctionControl
    | .inheritedBy52 _ | .yieldToPriorityPartyUnderSignControl | .stopAndLookBeforeEntry |
      .yieldToVehicleFromRightRoad | .noLightOrOfficerYieldToStraightVehicle |
      .rightTurnYieldToOpposingLeft => uncontrolledRuleControl j.control s.junctionControl
    | .under51 _ | .signalJunctionYieldToStraightVehicle | .signalJunctionYieldToPedestrian |
      .greenSignalDoNotObstructReleasedTraffic => signalRuleControl j.control s.junctionControl
  RoadTrafficJunction.assess { j with control := control } rule

@[legal_model] def Scene.assessMotorSignal (s : Scene) (rule : RoadTrafficSignal.Rule) : Assessment :=
  let f := s.motorForPair
  RoadTrafficSignal.assess { f with junction := { f.junction with
    control := signalRuleControl f.junction.control s.junctionControl } } rule

@[legal_model] def Scene.assessNonMotor (s : Scene) (rule : RoadTrafficNonMotorJunction.Rule) : Assessment :=
  let nearby := s.nonMotorControl
  let control := match rule with
    | .under68 _ | .stopInOrderOutsideStopLine | .stopInOrderOutsideJunction |
      .mayTurnRightWithinOwnLane | .waitInOrderWhenRightTurnCannotStayInLane =>
        signalRuleControl nearby s.junctionControl
    | .inheritedBy69 _ | .yieldToPriorityPartyUnderSignControl | .slowOrStopAndLookOutsideJunction |
      .yieldToVehicleFromRightRoad | .rightTurnYieldToOpposingLeft =>
        uncontrolledRuleControl nearby s.junctionControl
  RoadTrafficNonMotorJunction.assess control s.nonMotorForPair rule

@[legal_model] def Scene.assessNonMotorStopAndWithinLaneTurn (s : Scene) :
    RoadTrafficNonMotorJunction.StopAndTurnAssessment :=
  RoadTrafficNonMotorJunction.assessStopAndWithinLaneTurn
    (signalRuleControl s.nonMotorControl s.junctionControl) s.nonMotorForPair

@[legal_model] def Scene.assessPedestrian (s : Scene) (rule : PedestrianRule) : Assessment :=
  let otherSignalOnSameRoad :=
    s.nonMotorApproachOnMotorRoad.both (signalsPresent s.nonMotorControl)
  let pedestrian := s.pedestrian.checkRoadSignals otherSignalOnSameRoad
  RoadTrafficJunctionPairs.assessPedestrian pedestrian s.motor.junction.control rule

/-- Applicability of the 2008 State Council Legislative Affairs Office reply
(国法秘政函〔2008〕393号), including its reach to this mixed vehicle pair. -/
@[legal_auxiliary "国法秘政函〔2008〕393号复函对机非混合组合适用性的显式解释开关"]
inductive ReplyApplicability where
  | unconfirmed
  | confirmedApplicable
  deriving DecidableEq, Repr

@[legal_auxiliary "无控路口互让情形相对通行顺序的比较结果枚举"]
inductive ReciprocalPassingOrder where
  | noReciprocalYield
  | triggersUnresolved
  | orderUnresolved
  | motorFirstUnderReply
  deriving DecidableEq, Repr

/-- Assess precedence for the particular reciprocal pattern in Arts. 52(2)
and 69 → 68(1). The reply's third case is an explicit interpretation input.
The result concerns relative order for this pair, not clearance to enter. -/
@[legal_model] def Scene.assessReciprocalPassingOrder (s : Scene) (reply : ReplyApplicability) :
    ReciprocalPassingOrder :=
  match s.assessMotor .yieldToVehicleFromRightRoad,
      s.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) with
  | .applies, .applies =>
    match reply with
    | .unconfirmed => .orderUnresolved
    | .confirmedApplicable => .motorFirstUnderReply
  | .triggerAbsent, _ | _, .triggerAbsent => .noReciprocalYield
  | _, _ => .triggersUnresolved

/-- The literal, strict-order reading treats each triggered yield as requiring
the other vehicle to pass first. Model only the two conflicting movements. -/
@[legal_model] def Scene.satisfiesLiteralPassingOrder (s : Scene) (motorPass nonMotorPass : Nat) : Prop :=
  (s.assessMotor .yieldToVehicleFromRightRoad = .applies → nonMotorPass < motorPass) ∧
  (s.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) = .applies → motorPass < nonMotorPass)

@[legal_source] def sourceLaw47 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 47, "0"⟩
  quotation := "机动车行经人行横道时，应当减速行驶；遇行人正在通过人行横道，应当停车让行。\n机动车行经没有交通信号的道路时，遇行人横过道路，应当避让。"

@[legal_source] def sourceReg52Local : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 52, "1"⟩
  quotation := "机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第五十一条第(二)项、第(三)项的规定外，还应当遵守下列规定：\n(一)有交通标志、标线控制的，让优先通行的一方先行；\n(二)没有交通标志、标线控制的，在进入路口前停车瞭望，让右方道路的来车先行；\n(三)转弯的机动车让直行的车辆先行；\n(四)相对方向行驶的右转弯的机动车让左转弯的车辆先行。"

@[legal_source] def sourceReg68Local : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 68, "1"⟩
  quotation := "非机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：\n(一)转弯的非机动车让直行的车辆、行人优先通行；\n(二)遇有前方路口交通阻塞时，不得进入路口；\n(三)向左转弯时，靠路口中心点的右侧转弯；\n(四)遇有停止信号时，应当依次停在路口停止线以外。没有停止线的，停在路口以外；\n(五)向右转弯遇有同方向前车正在等候放行信号时，在本车道内能够转弯的，可以通行；不能转弯的，依次等候。"

@[legal_source] def sourceReg69Local : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 69, "1"⟩
  quotation := "非机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第六十八条第(一)项、第(二)项和第(三)项的规定外，还应当遵守下列规定：\n(一)有交通标志、标线控制的，让优先通行的一方先行；\n(二)没有交通标志、标线控制的，在路口外慢行或者停车瞭望，让右方道路的来车先行；\n(三)相对方向行驶的右转弯的非机动车让左转弯的车辆先行。"

@[legal_model] def junctionPairsBinding :
    LegalModel ((PedestrianFacts → ControlFacts → PedestrianRule → Assessment) ×
      (PedestrianRule → Option TextPosition) ×
      (Scene → RoadTrafficJunction.Rule → Assessment) ×
      (Scene → RoadTrafficSignal.Rule → Assessment) ×
      (Scene → RoadTrafficNonMotorJunction.Rule → Assessment) ×
      (Scene → RoadTrafficNonMotorJunction.StopAndTurnAssessment) ×
      (Scene → PedestrianRule → Assessment) ×
      (Scene → ReplyApplicability → ReciprocalPassingOrder) ×
      (Scene → Nat → Nat → Prop)) :=
  ⟨{ source := sourceLaw47
     methods := [.literal, .systematic]
     conclusion := "在同一交叉路口成对联立机动车、非机动车与行人三方义务，支持分来向不对称管制评估，并刻画条例52(2)与69→68(1)互让严格先后无解与393号复函开关。"
     scopeNote := "仅评估给定来向与控制状态下的义务触发及相对先后；整体优先顺序与分时履行方案另行核验。"
     supporting :=
       [⟨sourceReg52Local, .relatedProvision, "条例第52条第(二)项规定无控路口让右方道路来车先行。"⟩,
        ⟨sourceReg68Local, .relatedProvision, "条例第68条第(一)项规定转弯的非机动车让直行的车辆、行人优先通行。"⟩,
        ⟨sourceReg69Local, .relatedProvision, "条例第69条援引第68条第(一)项至无灯无交警路口。"⟩]
     externalFacts := ["各来向设施与交警状态、两车相对来向与运动方向、行人过街事实及393号复函适用前提。"] },
   (assessPedestrian, PedestrianRule.citation, Scene.assessMotor, Scene.assessMotorSignal,
    Scene.assessNonMotor, Scene.assessNonMotorStopAndWithinLaneTurn, Scene.assessPedestrian,
    Scene.assessReciprocalPassingOrder, Scene.satisfiesLiteralPassingOrder)⟩

@[legal_model] def pedestrianRuleScope : LegalModel (List PedestrianRule) :=
  ⟨{ source := sourceLaw47
     methods := [.literal]
     conclusion := "法第47条两款明列人行横道减速行驶、遇行人通过停车让行及无信号道路遇行人横过避让三项义务。"
     scopeNote := "覆盖法第47条第1、2款全部三项行人保护义务。" },
   [.slowAtCrosswalk, .stopAndYieldAtCrosswalk, .avoidPedestrianOnRoadWithoutTrafficSignals]⟩

@[legal_model] def pedestrianRuleMapping : LegalModel.EnumerationMapping pedestrianRuleScope :=
  { entries :=
      [("应当减速行驶", [.slowAtCrosswalk]),
       ("应当停车让行", [.stopAndYieldAtCrosswalk]),
       ("应当避让", [.avoidPedestrianOnRoadWithoutTrafficSignals])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem pedestrian_citations_resolve (rule : PedestrianRule) : rule.citation.isSome = true := by
  cases rule <;> decide

theorem reciprocal_yield_excludes_literal_strict_order (s : Scene)
    (motorYields : s.assessMotor .yieldToVehicleFromRightRoad = .applies)
    (nonMotorYields : s.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) = .applies) :
    ¬ ∃ motorPass nonMotorPass : Nat, s.satisfiesLiteralPassingOrder motorPass nonMotorPass := by
  rintro ⟨motorPass, nonMotorPass, motorOrder, nonMotorOrder⟩
  exact Nat.lt_asymm (motorOrder motorYields) (nonMotorOrder nonMotorYields)

theorem reciprocal_order_depends_on_reply_applicability (s : Scene)
    (motorYields : s.assessMotor .yieldToVehicleFromRightRoad = .applies)
    (nonMotorYields : s.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) = .applies) :
    s.assessReciprocalPassingOrder .unconfirmed = .orderUnresolved ∧
    s.assessReciprocalPassingOrder .confirmedApplicable = .motorFirstUnderReply := by
  simp [Scene.assessReciprocalPassingOrder, motorYields, nonMotorYields]

@[legal_auxiliary "用于边界示例的无设备控制常量"]
private def noDevices : ControlFacts := ⟨.absent, .no, .absent, .no⟩
@[legal_auxiliary "用于边界示例的有信号灯控制常量"]
private def withLights : ControlFacts := ⟨.controls, .no, .presentControlUnknown, .no⟩

@[legal_auxiliary "用于互让存在性证明的无控路口双车基准场景常量"]
private def unmarked : Scene :=
  { approach := .nonMotorOnMotorRight
    motor := {
      junction := {
        control := noDevices
        movement := .straight
        enteringRoundabout := .no
        motorVehicleAlreadyInside := .no
        night := .no
        directionIndicatorLightsPresent := .no
        straightVehicleEncountered := .no
        pedestrianEncountered := .no
        signalIndication := .noGoverningIndication
        releasedStraightVehicleOrPedestrian := .no
        priorityPartyUnderSignControl := .no
        vehicleApproachesFromRightRoad := .no
        opposingVehicleTurnsLeft := .no
        priorityVehicleEncountered := .unknown }
      guideLanePresent := .no
      position := .outsideJunctionWithoutStopLine
      positionAtYellowOnset := .unknown
      leadVehicleWaitingInSameLane := .no
      rightTurnDoesNotObstructReleasedTraffic := .unknown }
    nonMotor := {
      movement := .left
      straightVehicleEncountered := .no
      pedestrianEncountered := .no
      junctionAheadCongested := .no
      stopSignalForMovement := .no
      position := .outsideJunctionWithoutStopLine
      sameDirectionLeadWaiting := .no
      canTurnWithinOwnLane := .unknown
      priorityPartyUnderSignControl := .no
      vehicleApproachesFromRightRoad := .no
      opposingVehicleTurnsLeft := .no }
    pedestrian := ⟨.no, .no, .no, .no, .no, .yes⟩ }

theorem reciprocal_yield_can_trigger_in_one_scene :
    ∃ s : Scene, s.assessMotor .yieldToVehicleFromRightRoad = .applies ∧
      s.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) = .applies ∧
      s.assessMotor .slowAtJunctionWithoutDevicesOrOfficer = .applies ∧
      s.assessMotor .stopAndLookBeforeEntry = .applies ∧
      s.assessNonMotor .slowOrStopAndLookOutsideJunction = .applies :=
  ⟨unmarked, by decide⟩

example : unmarked.assessReciprocalPassingOrder .unconfirmed = .orderUnresolved ∧
    unmarked.assessReciprocalPassingOrder .confirmedApplicable = .motorFirstUnderReply :=
  reciprocal_order_depends_on_reply_applicability unmarked (by decide) (by decide)

example : ({ unmarked with nonMotor := { unmarked.nonMotor with movement := .right } } :
    Scene).assessReciprocalPassingOrder .confirmedApplicable = .motorFirstUnderReply := by decide

example : ({ unmarked with approach := .unknown } : Scene).assessReciprocalPassingOrder
    .confirmedApplicable = .triggersUnresolved := by decide

example : ({ unmarked with nonMotor := { unmarked.nonMotor with movement := .straight } } :
    Scene).assessReciprocalPassingOrder .confirmedApplicable = .noReciprocalYield := by decide

@[legal_auxiliary "构造对向行驶成对场景的示例辅助函数"]
private def opposite (motor nonMotor : Movement) : Scene :=
  { unmarked with
    approach := .opposing
    motor := { unmarked.motor with junction := { unmarked.motor.junction with movement := motor } }
    nonMotor := { unmarked.nonMotor with movement := nonMotor } }

example : (opposite .right .left).assessMotor .rightTurnYieldToOpposingLeft = .applies ∧
    (opposite .right .left).assessNonMotor .rightTurnYieldToOpposingLeft = .triggerAbsent ∧
    (opposite .left .right).assessMotor .rightTurnYieldToOpposingLeft = .triggerAbsent ∧
    (opposite .left .right).assessNonMotor .rightTurnYieldToOpposingLeft = .applies := by decide

example : (opposite .left .left).assessMotor (.inheritedBy52 .turnLeftOfJunctionCentre) = .applies ∧
    (opposite .left .left).assessNonMotor (.inheritedBy69 .turnRightOfCentreWhenTurningLeft) =
      .applies := by decide

@[legal_auxiliary "将成对场景切换为有信号灯控制的示例辅助函数"]
private def controlled (s : Scene) : Scene :=
  { s with
    motor := { s.motor with junction := { s.motor.junction with
      control := withLights
      signalIndication := .green } }
    pedestrian := { s.pedestrian with roadWithoutTrafficSignals := .no } }

@[legal_auxiliary "用于边界示例的同向有等候前车双右转场景常量"]
private def twoRightTurnsWithWaitingLeads : Scene :=
  let s := controlled (opposite .right .right)
  { s with
    motor := { s.motor with
      junction := { s.motor.junction with signalIndication := .red .circular }
      leadVehicleWaitingInSameLane := .yes }
    nonMotor := { s.nonMotor with
      sameDirectionLeadWaiting := .yes
      canTurnWithinOwnLane := .yes } }

example : RoadTrafficSignal.assess twoRightTurnsWithWaitingLeads.motorForPair
      .waitBehindLeadVehicleOnRightTurn = .applies ∧
    twoRightTurnsWithWaitingLeads.assessNonMotor .mayTurnRightWithinOwnLane = .applies ∧
    twoRightTurnsWithWaitingLeads.assessNonMotor .waitInOrderWhenRightTurnCannotStayInLane =
      .triggerAbsent := by decide

@[legal_auxiliary "用于存在性证明的正在通过人行横道行人事实常量"]
private def crossingPedestrian : PedestrianFacts :=
  ⟨.yes, .yes, .yes, .yes, .yes, .no⟩

@[legal_auxiliary "用于存在性证明的有信号灯人行横道成对场景常量"]
private def signalledCrosswalk : Scene :=
  controlled { unmarked with pedestrian := crossingPedestrian }

theorem crosswalk_duties_iff (p : PedestrianFacts) (c : ControlFacts) :
    (assessPedestrian p c .slowAtCrosswalk = .applies ↔
      p.motorPassingCrosswalk = .yes ∧ c.officerDirectsHere = .no) ∧
    (assessPedestrian p c .stopAndYieldAtCrosswalk = .applies ↔
      p.motorPassingCrosswalk = .yes ∧ p.crossingThatCrosswalk = .yes ∧
      c.officerDirectsHere = .no) := by
  simp only [assessPedestrian]
  cases p.motorPassingCrosswalk <;> cases p.crossingThatCrosswalk <;>
    cases c.officerDirectsHere <;> decide

theorem controlled_crosswalk_preserves_independent_duties :
    ∃ s : Scene, s.assessMotor .followJunctionControl = .applies ∧
      s.assessNonMotor (.under68 .yieldToPedestrian) = .applies ∧
      s.assessPedestrian .slowAtCrosswalk = .applies ∧
      s.assessPedestrian .stopAndYieldAtCrosswalk = .applies ∧
      s.assessPedestrian .avoidPedestrianOnRoadWithoutTrafficSignals = .triggerAbsent :=
  ⟨signalledCrosswalk, by decide⟩

@[legal_auxiliary "用于边界示例的无信号灯人行横道场景常量"]
private def crosswalkWithoutLights : Scene :=
  { unmarked with
    motor := { unmarked.motor with junction := { unmarked.motor.junction with
      control := { noDevices with signsOrMarkings := .presentControlUnknown } } }
    pedestrian := crossingPedestrian }

example : crosswalkWithoutLights.assessPedestrian .stopAndYieldAtCrosswalk = .applies ∧
    crosswalkWithoutLights.assessNonMotor (.inheritedBy69 .yieldToPedestrian) = .applies ∧
    crosswalkWithoutLights.assessPedestrian .avoidPedestrianOnRoadWithoutTrafficSignals =
      .triggerAbsent := by decide

example : (controlled unmarked).assessNonMotor (.under68 .yieldToStraightVehicle) = .applies ∧
    (controlled unmarked).assessMotor .yieldToVehicleFromRightRoad = .triggerAbsent := by decide

@[legal_auxiliary "用于边界示例的无信号道路行人过街场景常量"]
private def pedestrianWithoutSignals : Scene :=
  { unmarked with pedestrian := ⟨.yes, .yes, .no, .no, .yes, .yes⟩ }

example : pedestrianWithoutSignals.assessPedestrian
      .avoidPedestrianOnRoadWithoutTrafficSignals = .applies ∧
    pedestrianWithoutSignals.assessPedestrian .slowAtCrosswalk = .triggerAbsent ∧
    pedestrianWithoutSignals.assessMotor .yieldToPedestrianAtJunctionWithoutDevicesOrOfficer =
      .applies ∧
    pedestrianWithoutSignals.assessNonMotor (.inheritedBy69 .yieldToPedestrian) =
      .applies := by decide

example : ({ pedestrianWithoutSignals with pedestrian :=
    { pedestrianWithoutSignals.pedestrian with motorEncountersPedestrian := .no } } :
    Scene).assessPedestrian .avoidPedestrianOnRoadWithoutTrafficSignals = .triggerAbsent := by decide

example : ({ signalledCrosswalk with pedestrian := { crossingPedestrian with
    roadWithoutTrafficSignals := .yes } } : Scene).assessPedestrian
      .avoidPedestrianOnRoadWithoutTrafficSignals = .unknownFacts := by decide

example : assessPedestrian ⟨.no, .yes, .no, .no, .yes, .unknown⟩ noDevices
    .avoidPedestrianOnRoadWithoutTrafficSignals = .unknownFacts := by decide

@[legal_auxiliary "仅标志控制常量"]
private def signOnly : ControlFacts := { noDevices with signsOrMarkings := .controls }
@[legal_auxiliary "仅信号灯控制常量"]
private def lightsOnly : ControlFacts := { noDevices with signalLights := .controls }
@[legal_auxiliary "其余来向控制未知常量"]
private def unknownApproaches : ControlFacts := ⟨.unknown, .unknown, .unknown, .unknown⟩

@[legal_auxiliary "用于存在性证明的机动车标志控与非机动车灯控分离场景常量"]
private def motorSignNonMotorSignal : Scene :=
  let s := opposite .left .right
  let withStopLine := { lightsOnly with signsOrMarkings := .presentControlUnknown }
  { s with
    approachControls := .separate withStopLine unknownApproaches
    motor := { s.motor with junction := { s.motor.junction with control := signOnly } }
    nonMotor := { s.nonMotor with
      position := .beforeStopLine
      stopSignalForMovement := RoadTrafficNonMotorJunction.stopSignalFromIndication
        .right .yes (.red .directionalStop)
      sameDirectionLeadWaiting := .yes
      canTurnWithinOwnLane := .yes } }

theorem sign_and_signal_approaches_keep_separate_duties :
    ∃ s : Scene,
      s.assessMotor .followJunctionControl = .applies ∧
      s.assessMotor .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent ∧
      s.assessMotor .stopAndLookBeforeEntry = .triggerAbsent ∧
      s.assessMotorSignal .redProhibition = .triggerAbsent ∧
      s.assessNonMotor .rightTurnYieldToOpposingLeft = .triggerAbsent ∧
      s.assessNonMotor .stopInOrderOutsideStopLine = .applies ∧
      s.assessNonMotorStopAndWithinLaneTurn = .reviewConcurrentStopAndPermission :=
  ⟨motorSignNonMotorSignal, by decide⟩

@[legal_auxiliary "用于边界示例的机动车灯控与非机动车无控分离场景常量"]
private def motorSignalNonMotorUncontrolled : Scene :=
  let s := controlled unmarked
  { s with approachControls := .separate noDevices unknownApproaches }

example : motorSignalNonMotorUncontrolled.assessMotor .followJunctionControl = .applies ∧
    motorSignalNonMotorUncontrolled.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) =
      .triggerAbsent ∧
    motorSignalNonMotorUncontrolled.assessNonMotor (.under68 .yieldToStraightVehicle) =
      .unknownFacts ∧
    -- Under a local-only reading of Art. 69, the turning duty would instead apply.
    RoadTrafficNonMotorJunction.assess motorSignalNonMotorUncontrolled.nonMotorControl
      motorSignalNonMotorUncontrolled.nonMotorForPair (.inheritedBy69 .yieldToStraightVehicle) =
        .applies := by decide

@[legal_auxiliary "用于边界示例的机动车标志控与非机动车无标志分离场景常量"]
private def motorSignNonMotorUnmarked : Scene :=
  { unmarked with
    approachControls := .separate noDevices noDevices
    motor := { unmarked.motor with junction := { unmarked.motor.junction with
      control := signOnly
      priorityPartyUnderSignControl := .yes } } }

example : motorSignNonMotorUnmarked.assessMotor .yieldToPriorityPartyUnderSignControl = .applies ∧
    motorSignNonMotorUnmarked.assessNonMotor .slowOrStopAndLookOutsideJunction = .unknownFacts ∧
    motorSignNonMotorUnmarked.assessNonMotor (.inheritedBy69 .yieldToStraightVehicle) =
      .applies := by decide

@[legal_auxiliary "用于边界示例的另一来向有信号灯行人场景常量"]
private def otherApproachLights : Scene :=
  { pedestrianWithoutSignals with
    approachControls := .separate lightsOnly unknownApproaches }

example : Scene.assessPedestrian { otherApproachLights with nonMotorApproachOnMotorRoad := .yes }
      .avoidPedestrianOnRoadWithoutTrafficSignals = .unknownFacts ∧
    Scene.assessPedestrian { otherApproachLights with nonMotorApproachOnMotorRoad := .no }
      .avoidPedestrianOnRoadWithoutTrafficSignals = .applies := by decide

@[legal_auxiliary "用于边界示例的仅非机动车来向有交警分离场景常量"]
private def nonMotorOfficer : Scene :=
  let officer := { noDevices with officerDirectsHere := .yes }
  { unmarked with approachControls := .separate officer unknownApproaches }

example : ({ unmarked with approachControls := .separate noDevices unknownApproaches } :
    Scene).assessMotor .slowAtJunctionWithoutDevicesOrOfficer = .unknownFacts ∧
    nonMotorOfficer.assessNonMotor .slowOrStopAndLookOutsideJunction = .triggerAbsent ∧
    nonMotorOfficer.assessMotor .followJunctionControl = .triggerAbsent ∧
    nonMotorOfficer.assessMotor .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent := by decide

end CnLaw.Semantics.RoadTrafficJunctionPairs
