import CnLaw.Semantics.Administrative.RoadTraffic.Signal

/-! Non-motor vehicles at junctions: Regulations Arts. 68 and 69.
The assessment checks each textual trigger separately, including the
within-lane right-turn permission and any concurrent prohibition or duty. -/

namespace CnLaw.Semantics.RoadTrafficNonMotorJunction

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction (ControlFacts Movement Assessment SignalIndication assessWithOfficer noLightOrOfficerGate)
open RoadTrafficJunctionReferences (art69InheritedItems?)
open RoadTrafficSignal (ApproachPosition circularRedRightException)

@[legal_model] structure JunctionFacts where
  movement : Movement
  straightVehicleEncountered : Fact
  pedestrianEncountered : Fact
  junctionAheadCongested : Fact
  /-- Effective stopping indication for this movement, after resolving its
  governing signal and any applicable signal exception. -/
  stopSignalForMovement : Fact
  position : ApproachPosition
  /-- A vehicle ahead in the same direction is waiting for a release signal. -/
  sameDirectionLeadWaiting : Fact
  /-- Physical path capability independent of whether the movement is authorized. -/
  canTurnWithinOwnLane : Fact
  priorityPartyUnderSignControl : Fact
  vehicleApproachesFromRightRoad : Fact
  opposingVehicleTurnsLeft : Fact

@[legal_model, legal_non_action] inductive SharedDuty where
  | yieldToStraightVehicle
  | yieldToPedestrian
  | doNotEnterCongestedJunction
  | turnRightOfCentreWhenTurningLeft
  deriving DecidableEq, Repr

@[legal_model] def SharedDuty.itemPath : SharedDuty → List Nat
  | .yieldToStraightVehicle | .yieldToPedestrian => [1, 1]
  | .doNotEnterCongestedJunction => [1, 2]
  | .turnRightOfCentreWhenTurningLeft => [1, 3]

@[legal_auxiliary "非机动车路口规则分派标签，具体法条锚点与触发逻辑由 Rule.citation 与 assess 绑定"]
inductive Rule where
  | under68 (duty : SharedDuty)
  | inheritedBy69 (duty : SharedDuty)
  | stopInOrderOutsideStopLine
  | stopInOrderOutsideJunction
  | mayTurnRightWithinOwnLane
  | waitInOrderWhenRightTurnCannotStayInLane
  | yieldToPriorityPartyUnderSignControl
  | slowOrStopAndLookOutsideJunction
  | yieldToVehicleFromRightRoad
  | rightTurnYieldToOpposingLeft
  deriving DecidableEq, Repr

@[legal_model] def Rule.citation : Rule → Option TextPosition
  | .under68 duty => TextPosition.ofPath? Generated.corpusDigest?
      Generated.RoadTrafficSafetyLawImpl.sec_68 duty.itemPath
  | .inheritedBy69 duty => do
    let items ← art69InheritedItems?
    items.find? (fun item => item.path == duty.itemPath)
  | .stopInOrderOutsideStopLine | .stopInOrderOutsideJunction =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_68 [1, 4]
  | .mayTurnRightWithinOwnLane | .waitInOrderWhenRightTurnCannotStayInLane =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_68 [1, 5]
  | .yieldToPriorityPartyUnderSignControl =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_69 [1, 1]
  | .slowOrStopAndLookOutsideJunction | .yieldToVehicleFromRightRoad =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_69 [1, 2]
  | .rightTurnYieldToOpposingLeft =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_69 [1, 3]

@[legal_model] private def sharedTrigger (f : JunctionFacts) : SharedDuty → Fact
  | .yieldToStraightVehicle => f.movement.isTurn.both f.straightVehicleEncountered
  | .yieldToPedestrian => f.movement.isTurn.both f.pedestrianEncountered
  | .doNotEnterCongestedJunction => f.junctionAheadCongested
  | .turnRightOfCentreWhenTurningLeft => f.movement.isLeft

@[legal_model] private def waitingAhead (f : JunctionFacts) : Fact :=
  f.movement.isRight.both f.sameDirectionLeadWaiting

@[legal_model] private def ruleTrigger (control : ControlFacts) (f : JunctionFacts) : Rule → Fact
  | .under68 d => control.lightsControl.both (sharedTrigger f d)
  | .inheritedBy69 d => (noLightOrOfficerGate control).both (sharedTrigger f d)
  | .stopInOrderOutsideStopLine => control.lightsControl.both
      (f.stopSignalForMovement.both f.position.needsStopOutsideLine)
  | .stopInOrderOutsideJunction => control.lightsControl.both
      (f.stopSignalForMovement.both f.position.needsStopOutsideJunction)
  | .mayTurnRightWithinOwnLane => control.lightsControl.both
      ((waitingAhead f).both f.canTurnWithinOwnLane)
  | .waitInOrderWhenRightTurnCannotStayInLane => control.lightsControl.both
      ((waitingAhead f).both f.canTurnWithinOwnLane.negate)
  | .yieldToPriorityPartyUnderSignControl => (noLightOrOfficerGate control).both
      (control.signsOrMarkingsControl.both f.priorityPartyUnderSignControl)
  | .slowOrStopAndLookOutsideJunction => (noLightOrOfficerGate control).both
      control.signsOrMarkingsControl.negate
  | .yieldToVehicleFromRightRoad => (noLightOrOfficerGate control).both
      (control.signsOrMarkingsControl.negate.both f.vehicleApproachesFromRightRoad)
  | .rightTurnYieldToOpposingLeft => (noLightOrOfficerGate control).both
      (f.movement.isRight.both f.opposingVehicleTurnsLeft)

@[legal_model] def assess (control : ControlFacts) (f : JunctionFacts) (rule : Rule) : Assessment :=
  assessWithOfficer (ruleTrigger control f rule) control.officerDirectsHere

/-- The input indication has already been identified as governing this maneuver.
The general red-light rules use Art. 38(1)(3) and (3). Yellow and other
indications retain the existing separate determination. -/
@[legal_model] def stopSignalFromIndication (movement : Movement) (doesNotObstruct : Fact) :
    SignalIndication → Fact
  | .red kind => (circularRedRightException movement.isRight doesNotObstruct (.red kind)).negate
  | .green | .noGoverningIndication => .no
  | .yellow | .other | .unknown => .unknown

/-- Art. 38(2) can select the motor-vehicle signal when the junction lacks
both specified types of signal. A signal for a different approach supplies
no governing indication for this movement. An unresolved assignment is unknown. -/
@[legal_model] def stopSignalFromMotorFallback (movement : Movement) (doesNotObstruct : Fact)
    (nonMotorLightsPresent pedestrianLightsPresent governsApproach : Fact)
    (indication : SignalIndication) : Fact :=
  if nonMotorLightsPresent.negate.both (pedestrianLightsPresent.negate.both governsApproach) == .yes
  then stopSignalFromIndication movement doesNotObstruct indication
  else .unknown

@[legal_auxiliary "条例第68条第4项停车义务与第5项本车道内右转许可并存比较结果枚举"]
inductive StopAndTurnAssessment where
  | stopDutyOnly
  | withinLanePermissionOnly
  | reviewConcurrentStopAndPermission
  | neither
  | unknownFacts
  | reviewOfficerDirection
  deriving DecidableEq, Repr

/-- Comparison limited to items 4 and 5. A triggered permission describes the
within-lane branch. Where a stop duty also triggers, the text leaves their
priority open. The comparison does not authorize entry into the junction. -/
@[legal_model] def assessStopAndWithinLaneTurn (control : ControlFacts) (f : JunctionFacts) :
    StopAndTurnAssessment :=
  let stop := (ruleTrigger control f .stopInOrderOutsideStopLine).either
    (ruleTrigger control f .stopInOrderOutsideJunction)
  let turn := ruleTrigger control f .mayTurnRightWithinOwnLane
  match assessWithOfficer stop control.officerDirectsHere,
      assessWithOfficer turn control.officerDirectsHere with
  | .reviewOfficerDirection, _ | _, .reviewOfficerDirection => .reviewOfficerDirection
  | .applies, .applies => .reviewConcurrentStopAndPermission
  | .applies, .triggerAbsent => .stopDutyOnly
  | .triggerAbsent, .applies => .withinLanePermissionOnly
  | .triggerAbsent, .triggerAbsent => .neither
  | _, _ => .unknownFacts

@[legal_source] def sourceReg68 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 68, "1"⟩
  quotation := "非机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：(一)转弯的非机动车让直行的车辆、行人优先通行；(二)遇有前方路口交通阻塞时，不得进入路口；(三)向左转弯时，靠路口中心点的右侧转弯；(四)遇有停止信号时，应当依次停在路口停止线以外。没有停止线的，停在路口以外；(五)向右转弯遇有同方向前车正在等候放行信号时，在本车道内能够转弯的，可以通行；不能转弯的，依次等候。"

@[legal_source] def sourceReg69 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 69, "1"⟩
  quotation := "非机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第六十八条第(一)项、第(二)项和第(三)项的规定外，还应当遵守下列规定：(一)有交通标志、标线控制的，让优先通行的一方先行；(二)没有交通标志、标线控制的，在路口外慢行或者停车瞭望，让右方道路的来车先行；(三)相对方向行驶的右转弯的非机动车让左转弯的车辆先行。"

@[legal_source] def sourceReg38Local : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 38, "2"⟩
  quotation := "在未设置非机动车信号灯和人行横道信号灯的路口，非机动车和行人应当按照机动车信号灯的表示通行。"

@[legal_model] def nonMotorJunctionBinding :
    LegalModel ((ControlFacts → JunctionFacts → Rule → Assessment) ×
      (Rule → Option TextPosition) ×
      (Movement → Fact → SignalIndication → Fact) ×
      (Movement → Fact → Fact → Fact → Fact → SignalIndication → Fact) ×
      (ControlFacts → JunctionFacts → StopAndTurnAssessment)) :=
  ⟨{ source := sourceReg68
     methods := [.literal, .systematic]
     conclusion := "分别评估实施条例第68、69条及第38条第2款非机动车通过交叉路口的各项义务、右转本车道许可及停让并发审查状态。"
     scopeNote := "各项规则独立评估；第68条第4项停止义务与第5项本车道右转许可同时触发时返回并发解释待核状态。"
     supporting :=
       [⟨sourceReg69, .relatedProvision, "条例第69条规定无灯无交警路口非机动车援引及标志、让右、对向左转规则。"⟩,
        ⟨sourceReg38Local, .relatedProvision, "条例第38条第2款规定无非机动车灯与行人灯时参照机动车信号灯通行。"⟩]
     externalFacts := ["交通控制方式、行驶方向、前方阻塞、停止信号、本车道内转弯空间及相遇对象事实。"] },
   (assess, Rule.citation, stopSignalFromIndication, stopSignalFromMotorFallback,
    assessStopAndWithinLaneTurn)⟩

@[legal_model] def sharedDutyScope : LegalModel (List SharedDuty) :=
  ⟨{ source := sourceReg68
     methods := [.literal]
     conclusion := "条例第68条第(一)(二)(三)项明列转弯让直行车辆及行人、阻塞禁入路口与靠中心点右侧左转四项基础义务。"
     scopeNote := "同时为第69条明示援引之义务集合。" },
   [.yieldToStraightVehicle, .yieldToPedestrian, .doNotEnterCongestedJunction,
    .turnRightOfCentreWhenTurningLeft]⟩

@[legal_model] def sharedDutyMapping : LegalModel.EnumerationMapping sharedDutyScope :=
  { entries :=
      [("让直行的车辆", [.yieldToStraightVehicle]),
       ("行人优先通行", [.yieldToPedestrian]),
       ("不得进入路口", [.doNotEnterCongestedJunction]),
       ("靠路口中心点的右侧转弯", [.turnRightOfCentreWhenTurningLeft])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem stop_and_within_lane_permission_require_interpretation
    (control : ControlFacts) (f : JunctionFacts)
    (stop : assess control f .stopInOrderOutsideStopLine = .applies ∨
      assess control f .stopInOrderOutsideJunction = .applies)
    (turn : assess control f .mayTurnRightWithinOwnLane = .applies) :
    assessStopAndWithinLaneTurn control f = .reviewConcurrentStopAndPermission := by
  unfold assess at stop turn
  unfold assessStopAndWithinLaneTurn
  cases first : ruleTrigger control f .stopInOrderOutsideStopLine <;>
    cases second : ruleTrigger control f .stopInOrderOutsideJunction <;>
    cases permit : ruleTrigger control f .mayTurnRightWithinOwnLane <;>
    cases officer : control.officerDirectsHere <;>
    simp [first, second, permit, officer, assessWithOfficer, Fact.either, Fact.negate, Fact.both] at *

theorem rule_citations_resolve (rule : Rule) : rule.citation.isSome = true := by
  cases rule with
  | under68 d => cases d <;> decide
  | inheritedBy69 d => cases d <;> decide +kernel
  | _ => decide

theorem inherited_duties_pin_item_paths (d : SharedDuty) :
    ((Rule.inheritedBy69 d).citation.map (·.path)) = some d.itemPath := by
  cases d <;> decide +kernel

theorem inherited_duty_excluded_by_officer (control : ControlFacts) (f : JunctionFacts) (d : SharedDuty)
    (h : control.officerDirectsHere = .yes) :
    assess control f (.inheritedBy69 d) = .triggerAbsent := by
  cases light : control.lightsControl <;>
    simp [assess, ruleTrigger, noLightOrOfficerGate, assessWithOfficer, h, light,
      Fact.both, Fact.negate]

theorem within_lane_permission_excludes_waiting_under_item_five (control : ControlFacts) (f : JunctionFacts)
    (h : assess control f .mayTurnRightWithinOwnLane = .applies) :
    assess control f .waitInOrderWhenRightTurnCannotStayInLane = .triggerAbsent := by
  cases lane : f.canTurnWithinOwnLane <;> cases light : control.lightsControl <;>
    cases lead : waitingAhead f <;> cases officer : control.officerDirectsHere <;>
    simp [assess, ruleTrigger, assessWithOfficer, lane, light, lead, officer, Fact.both, Fact.negate] at *

@[legal_auxiliary "用于边界示例的有信号灯非机动车控制常量"]
private def signalControl : ControlFacts := ⟨.controls, .no, .presentControlUnknown, .no⟩
@[legal_auxiliary "用于边界示例的有标志无信号灯非机动车控制常量"]
private def signControl : ControlFacts := ⟨.absent, .no, .controls, .no⟩

@[legal_auxiliary "用于边界示例的右转非机动车路口场景常量"]
private def controlledRight : JunctionFacts :=
  { movement := .right
    straightVehicleEncountered := .yes
    pedestrianEncountered := .yes
    junctionAheadCongested := .yes
    stopSignalForMovement := .no
    position := .beforeStopLine
    sameDirectionLeadWaiting := .yes
    canTurnWithinOwnLane := .yes
    priorityPartyUnderSignControl := .no
    vehicleApproachesFromRightRoad := .no
    opposingVehicleTurnsLeft := .yes }

example : assess signalControl controlledRight .mayTurnRightWithinOwnLane = .applies ∧
    assess signalControl controlledRight (.under68 .doNotEnterCongestedJunction) = .applies ∧
    assess signalControl controlledRight (.under68 .yieldToStraightVehicle) = .applies ∧
    assess signalControl controlledRight (.under68 .yieldToPedestrian) = .applies ∧
    assess signalControl controlledRight .rightTurnYieldToOpposingLeft = .triggerAbsent := by decide

example : assess signalControl { controlledRight with canTurnWithinOwnLane := .no }
    .waitInOrderWhenRightTurnCannotStayInLane = .applies := by decide

example : assess signalControl { controlledRight with canTurnWithinOwnLane := .unknown }
    .mayTurnRightWithinOwnLane = .unknownFacts := by decide

example : assess signalControl { controlledRight with stopSignalForMovement := .yes }
    .stopInOrderOutsideStopLine = .applies ∧
    assess signalControl { controlledRight with
      stopSignalForMovement := .yes
      position := .outsideJunctionWithoutStopLine } .stopInOrderOutsideJunction = .applies := by decide

example : assess signalControl { controlledRight with
    stopSignalForMovement := .yes
    position := .pastStopLine } .stopInOrderOutsideStopLine = .triggerAbsent := by decide

@[legal_auxiliary "用于边界示例的方向红灯右转非机动车场景常量"]
private def directionalStopRight : JunctionFacts :=
  { controlledRight with
    junctionAheadCongested := .no
    stopSignalForMovement := stopSignalFromIndication .right .yes (.red .directionalStop) }

example : assessStopAndWithinLaneTurn signalControl directionalStopRight =
    .reviewConcurrentStopAndPermission ∧
    assessStopAndWithinLaneTurn signalControl
      { directionalStopRight with position := .outsideJunctionWithoutStopLine } =
        .reviewConcurrentStopAndPermission := by decide

example : assessStopAndWithinLaneTurn signalControl
      { directionalStopRight with canTurnWithinOwnLane := .no } = .stopDutyOnly ∧
    assess signalControl { directionalStopRight with canTurnWithinOwnLane := .no }
      .waitInOrderWhenRightTurnCannotStayInLane = .applies := by decide

example : assessStopAndWithinLaneTurn signalControl
    { directionalStopRight with sameDirectionLeadWaiting := .no } = .stopDutyOnly := by decide

example : assessStopAndWithinLaneTurn signalControl
    { controlledRight with stopSignalForMovement :=
      stopSignalFromIndication .right .yes (.red .circular) } = .withinLanePermissionOnly ∧
    assessStopAndWithinLaneTurn signalControl
    { controlledRight with stopSignalForMovement :=
      stopSignalFromIndication .right .no (.red .circular) } =
        .reviewConcurrentStopAndPermission ∧
    assessStopAndWithinLaneTurn signalControl
    { controlledRight with stopSignalForMovement :=
      stopSignalFromIndication .right .unknown (.red .circular) } = .unknownFacts := by decide

example : assessStopAndWithinLaneTurn { signalControl with officerDirectsHere := .yes }
    directionalStopRight = .reviewOfficerDirection := by decide

example : stopSignalFromMotorFallback .right .yes .no .no .yes (.red .directionalStop) = .yes ∧
    stopSignalFromMotorFallback .right .yes .no .no .no (.red .directionalStop) = .unknown ∧
    stopSignalFromMotorFallback .right .yes .no .yes .yes (.red .directionalStop) = .unknown ∧
    stopSignalFromMotorFallback .right .yes .unknown .no .yes (.red .directionalStop) =
      .unknown := by decide

@[legal_auxiliary "用于边界示例的有标志控制非机动车场景常量"]
private def marked : JunctionFacts :=
  { controlledRight with
    sameDirectionLeadWaiting := .no
    priorityPartyUnderSignControl := .yes }

example : assess signControl marked .yieldToPriorityPartyUnderSignControl = .applies ∧
    assess signControl marked .slowOrStopAndLookOutsideJunction = .triggerAbsent ∧
    assess signControl marked .rightTurnYieldToOpposingLeft = .applies ∧
    assess signControl marked (.inheritedBy69 .doNotEnterCongestedJunction) = .applies ∧
    assess signControl marked .mayTurnRightWithinOwnLane = .triggerAbsent := by decide

example : assess signControl { marked with priorityPartyUnderSignControl := .unknown }
    .yieldToPriorityPartyUnderSignControl = .unknownFacts := by decide

example : assess { signControl with officerDirectsHere := .yes } marked
    (.inheritedBy69 .doNotEnterCongestedJunction) = .triggerAbsent ∧
    assess { signalControl with officerDirectsHere := .yes } controlledRight
      (.under68 .yieldToPedestrian) = .reviewOfficerDirection := by decide

example : assess ⟨.absent, .no, .absent, .yes⟩ marked
    .slowOrStopAndLookOutsideJunction = .unknownFacts := by decide

end CnLaw.Semantics.RoadTrafficNonMotorJunction
