import CnLaw.Semantics.Administrative.RoadTraffic.Junction

/-! Signal-controlled motor-vehicle junctions: Regulations Art. 38(1) and (3),
and Art. 51 items 1, 4, 5, 6 and item 7's second sentence. Individual duties
remain separate from the permission attached to a signal. -/

namespace CnLaw.Semantics.RoadTrafficSignal

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunction (JunctionFacts Assessment SignalIndication assessWithOfficer)

@[legal_auxiliary "跨模块共享的车辆相对停止线/路口位置观测枚举"]
inductive ApproachPosition where
  | beforeStopLine
  | pastStopLine
  | stopLinePositionUnknown
  | outsideJunctionWithoutStopLine
  | insideJunctionWithoutStopLine
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "判断车辆是否已越过停止线的纯辅助函数"]
def ApproachPosition.crossedStopLine : ApproachPosition → Fact
  | .pastStopLine => .yes
  | .beforeStopLine => .no
  | _ => .unknown

@[legal_auxiliary "判断是否须停在停止线以外的纯辅助函数"]
def ApproachPosition.needsStopOutsideLine : ApproachPosition → Fact
  | .beforeStopLine => .yes
  | .stopLinePositionUnknown | .unknown => .unknown
  | _ => .no

@[legal_auxiliary "判断无停止线时是否须停在路口以外的纯辅助函数"]
def ApproachPosition.needsStopOutsideJunction : ApproachPosition → Fact
  | .outsideJunctionWithoutStopLine => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model] structure SignalFacts where
  junction : JunctionFacts
  /-- Guide lanes applicable to the assessed approach. -/
  guideLanePresent : Fact
  position : ApproachPosition
  /-- A separately observed position when the steady yellow light first came on. -/
  positionAtYellowOnset : ApproachPosition
  /-- A preceding vehicle in the same lane is waiting for a release signal. -/
  leadVehicleWaitingInSameLane : Fact
  rightTurnDoesNotObstructReleasedTraffic : Fact

@[legal_model, legal_non_action] inductive Rule where
  | enterGuideLaneForIntendedMovement
  | proceedInOrderOnRelease
  | stopInOrderOutsideStopLine
  | stopInOrderOutsideJunction
  | waitBehindLeadVehicleOnRightTurn
  | yieldRightTurnToOpposingLeft
  | greenPermission
  | yellowContinuation
  | redProhibition
  | redRightPermission
  deriving DecidableEq, Repr

@[legal_model] def Rule.citation : Rule → Option TextPosition
  | .enterGuideLaneForIntendedMovement =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 1]
  | .proceedInOrderOnRelease =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 4]
  | .stopInOrderOutsideStopLine | .stopInOrderOutsideJunction =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 5]
  | .waitBehindLeadVehicleOnRightTurn =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 6]
  | .yieldRightTurnToOpposingLeft =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 7]
  | .greenPermission =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_38 [1, 1]
  | .yellowContinuation =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_38 [1, 2]
  | .redProhibition =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_38 [1, 3]
  | .redRightPermission =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_38 [3]

@[legal_model] def Rule.kind : Rule → NKind
  | .greenPermission | .yellowContinuation | .redRightPermission => .permission
  | .redProhibition => .prohibition
  | _ => .duty

/-- Art. 38(3) evaluates a right turn against its governing indication and
the traffic released on other paths. This condition is independent of a lead vehicle. -/
@[legal_model] def circularRedRightException (rightTurn doesNotObstruct : Fact)
    (indication : SignalIndication) : Fact :=
  let allowedMovement := rightTurn.both doesNotObstruct
  match indication with
  | .red .circular => allowedMovement
  | .red .directionalStop => .no
  | .red .unknown | .unknown => allowedMovement.both .unknown
  | _ => .no

@[legal_model] private def redRightException (f : SignalFacts) : Fact :=
  circularRedRightException f.junction.movement.isRight
    f.rightTurnDoesNotObstructReleasedTraffic f.junction.signalIndication

@[legal_model] private def redRestriction (f : SignalFacts) : Fact :=
  match f.junction.signalIndication with
  | .red _ => (redRightException f).negate
  | .unknown => .unknown
  | _ => .no

@[legal_model] private def releaseSignal (indication : SignalIndication) : Fact :=
  match indication with
  | .green => .yes
  | .other | .unknown => .unknown
  | _ => .no

@[legal_model] private def stopSignal (f : SignalFacts) : Fact :=
  match f.junction.signalIndication with
  | .red _ => redRestriction f
  | .green | .noGoverningIndication => .no
  | .yellow =>
    -- Art. 38(1)(2) establishes continuation when already across the line.
    -- Other yellow-light situations need their own stop-signal determination.
    match f.positionAtYellowOnset.crossedStopLine with
    | .yes => .no
    | _ => .unknown
  | .other | .unknown => .unknown

@[legal_model] private def ruleTrigger (f : SignalFacts) : Rule → Fact
  | .enterGuideLaneForIntendedMovement =>
    f.guideLanePresent.both (if f.junction.movement == .unknown then .unknown else .yes)
  | .proceedInOrderOnRelease => releaseSignal f.junction.signalIndication
  | .stopInOrderOutsideStopLine => (stopSignal f).both f.position.needsStopOutsideLine
  | .stopInOrderOutsideJunction => (stopSignal f).both f.position.needsStopOutsideJunction
  | .waitBehindLeadVehicleOnRightTurn =>
    f.junction.movement.isRight.both f.leadVehicleWaitingInSameLane
  | .yieldRightTurnToOpposingLeft =>
    f.junction.directionIndicatorStatus.negate.both f.junction.rightTurnAndOpposingLeft
  | .greenPermission => f.junction.signalIndication.isGreen
  | .yellowContinuation =>
    match f.junction.signalIndication with
    | .yellow => f.positionAtYellowOnset.crossedStopLine
    | .unknown => Fact.unknown.both f.positionAtYellowOnset.crossedStopLine
    | _ => .no
  | .redProhibition => redRestriction f
  | .redRightPermission => redRightException f

@[legal_model] private def directionIndicatorScopePending (f : SignalFacts) : Bool :=
  f.junction.control.lightsControl == .yes &&
  f.junction.directionIndicatorStatus == .yes &&
  f.junction.rightTurnAndOpposingLeft == .yes &&
  f.junction.signalIndication != .red .directionalStop

@[legal_model] private def ruleInterpretationPending (f : SignalFacts) : Rule → Bool
  | .yieldRightTurnToOpposingLeft => directionIndicatorScopePending f
  | _ => false

/-- Assesses the steady-light model. Flash-only junctions require separate
statutory classification for non-phase rules. -/
@[legal_model] def assess (f : SignalFacts) (r : Rule) : Assessment :=
  if ruleInterpretationPending f r then .reviewInterpretation
  else assessWithOfficer (f.junction.control.lightsControl.both (ruleTrigger f r))
    f.junction.control.officerDirectsHere

@[legal_source] def sourceReg38 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 38, "1"⟩
  quotation := "机动车信号灯和非机动车信号灯表示：(一)绿灯亮时，准许车辆通行，但转弯的车辆不得妨碍被放行的直行车辆、行人通行；(二)黄灯亮时，已越过停止线的车辆可以继续通行；(三)红灯亮时，禁止车辆通行。在未设置非机动车信号灯和人行横道信号灯的路口，非机动车和行人应当按照机动车信号灯的表示通行。红灯亮时，右转弯的车辆在不妨碍被放行的车辆、行人通行的情况下，可以通行。"

@[legal_source] def sourceReg51Local : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 51, "1"⟩
  quotation := "机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：(一)在划有导向车道的路口，按所需行进方向驶入导向车道；(二)准备进入环形路口的让已在路口内的机动车先行；(三)向左转弯时，靠路口中心点左侧转弯。转弯时开启转向灯，夜间行驶开启近光灯；(四)遇放行信号时，依次通过；(五)遇停止信号时，依次停在停止线以外。没有停止线的，停在路口以外；(六)向右转弯遇有同车道前车正在等候放行信号时，依次停车等候；(七)在没有方向指示信号灯的交叉路口，转弯的机动车让直行的车辆、行人先行。相对方向行驶的右转弯机动车让左转弯车辆先行。"

@[legal_model] def signalModelBinding :
    LegalModel ((SignalFacts → Rule → Assessment) × (Rule → Option TextPosition) ×
      (Rule → NKind) × (Fact → Fact → SignalIndication → Fact)) :=
  ⟨{ source := sourceReg38
     methods := [.literal, .systematic]
     conclusion := "分别评估实施条例第38条第1、3款绿灯/黄灯/红灯及右转例外与第51条第1、4、5、6、7项机动车信号灯路口规则。"
     scopeNote := "仅针对常亮信号灯控路口；闪光警告信号灯及方向指示灯下对向左转适用范围保留待核状态。"
     supporting := [⟨sourceReg51Local, .relatedProvision, "条例第51条规定导向车道、放行/停止信号及右转等候与让行义务。"⟩]
     externalFacts := ["导向车道、黄灯亮起瞬间越线位置、同车道前车等候及不妨碍被放行交通事实。"] },
   (assess, Rule.citation, Rule.kind, circularRedRightException)⟩

@[legal_model] def signalReg51RuleScope : LegalModel (List Rule) :=
  ⟨{ source := sourceReg51Local
     methods := [.literal]
     conclusion := "条例第51条第1、4、5、6、7项规定导向车道、放行通行、停线外/路口外、右转等候及让左转义务。"
     scopeNote := "仅对应条例第51条各项规则。" },
   [.enterGuideLaneForIntendedMovement, .proceedInOrderOnRelease, .stopInOrderOutsideStopLine,
    .stopInOrderOutsideJunction, .waitBehindLeadVehicleOnRightTurn, .yieldRightTurnToOpposingLeft]⟩

@[legal_model] def signalReg51RuleMapping : LegalModel.EnumerationMapping signalReg51RuleScope :=
  { entries :=
      [("驶入导向车道", [.enterGuideLaneForIntendedMovement]),
       ("依次通过", [.proceedInOrderOnRelease]),
       ("停在停止线以外", [.stopInOrderOutsideStopLine]),
       ("停在路口以外", [.stopInOrderOutsideJunction]),
       ("依次停车等候", [.waitBehindLeadVehicleOnRightTurn]),
       ("让左转弯车辆先行", [.yieldRightTurnToOpposingLeft])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def signalReg38RuleScope : LegalModel (List Rule) :=
  ⟨{ source := sourceReg38
     methods := [.literal]
     conclusion := "条例第38条第1、3款规定绿灯准许、黄灯越线继续通行、红灯禁止及红灯不妨碍右转通行。"
     scopeNote := "仅对应条例第38条信号灯表示规则。" },
   [.greenPermission, .yellowContinuation, .redProhibition, .redRightPermission]⟩

@[legal_model] def signalReg38RuleMapping : LegalModel.EnumerationMapping signalReg38RuleScope :=
  { entries :=
      [("准许车辆通行", [.greenPermission]),
       ("可以继续通行", [.yellowContinuation]),
       ("禁止车辆通行", [.redProhibition]),
       ("右转弯的车辆", [.redRightPermission])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem signal_rule_citations_resolve (r : Rule) : r.citation.isSome = true := by
  cases r <;> decide

theorem no_light_control_excludes_signal_rules (f : SignalFacts) (r : Rule)
    (h : f.junction.control.lightsControl = .no) :
    assess f r = .triggerAbsent := by
  cases r <;> simp [assess, ruleInterpretationPending, directionIndicatorScopePending, assessWithOfficer, h, Fact.both]

theorem yellow_continuation_iff_at_onset (f : SignalFacts)
    (lights : f.junction.control.lightsControl = .yes)
    (officer : f.junction.control.officerDirectsHere = .no)
    (yellow : f.junction.signalIndication = .yellow) :
    assess f .yellowContinuation = .applies ↔ f.positionAtYellowOnset = .pastStopLine := by
  cases h : f.positionAtYellowOnset <;>
    simp [assess, ruleInterpretationPending, assessWithOfficer, ruleTrigger, lights, officer, yellow, h,
      ApproachPosition.crossedStopLine, Fact.both]

theorem right_turn_waits_when_lead_vehicle_is_waiting (f : SignalFacts)
    (lights : f.junction.control.lightsControl = .yes)
    (officer : f.junction.control.officerDirectsHere = .no)
    (turn : f.junction.movement.isRight = .yes)
    (lead : f.leadVehicleWaitingInSameLane = .yes) :
    assess f .waitBehindLeadVehicleOnRightTurn = .applies := by
  simp [assess, ruleInterpretationPending, assessWithOfficer, ruleTrigger, lights, officer, turn, lead, Fact.both]

theorem proved_red_right_permission_excludes_red_prohibition (f : SignalFacts)
    (h : assess f .redRightPermission = .applies) :
    assess f .redProhibition = .triggerAbsent := by
  have unknownCannotPermit (hs : f.junction.signalIndication = .unknown) :
      redRightException f ≠ .yes := by
    rw [redRightException, hs]
    simp [circularRedRightException]
    generalize f.junction.movement.isRight.both f.rightTurnDoesNotObstructReleasedTraffic = a
    cases a <;> decide
  cases hl : f.junction.control.lightsControl <;>
    cases ho : f.junction.control.officerDirectsHere <;>
    cases hi : f.junction.signalIndication <;>
    cases he : redRightException f <;>
    simp [assess, ruleInterpretationPending, assessWithOfficer, ruleTrigger, redRestriction, Fact.both, Fact.negate,
      hl, ho, hi, he] at h ⊢
  exact unknownCannotPermit hi he

@[legal_auxiliary "用于边界示例的红灯右转基础路口场景常量"]
private def junction : JunctionFacts :=
  { control := ⟨.controls, .no, .absent, .no⟩
    movement := .right
    enteringRoundabout := .no
    motorVehicleAlreadyInside := .no
    night := .no
    directionIndicatorLightsPresent := .no
    straightVehicleEncountered := .no
    pedestrianEncountered := .no
    signalIndication := .red .circular
    releasedStraightVehicleOrPedestrian := .no
    priorityPartyUnderSignControl := .no
    vehicleApproachesFromRightRoad := .no
    opposingVehicleTurnsLeft := .yes
    priorityVehicleEncountered := .no }

@[legal_auxiliary "用于边界示例的圆屏红灯信号场景常量"]
private def red : SignalFacts :=
  ⟨junction, .yes, .beforeStopLine, .beforeStopLine, .yes, .yes⟩

@[legal_auxiliary "用于边界示例的绿灯信号场景常量"]
private def green : SignalFacts :=
  { red with junction := { junction with signalIndication := .green } }

@[legal_auxiliary "用于边界示例的黄灯信号场景常量"]
private def yellow : SignalFacts :=
  { red with junction := { junction with signalIndication := .yellow } }

example : assess red .enterGuideLaneForIntendedMovement = .applies := by decide
example : assess { red with guideLanePresent := .no } .enterGuideLaneForIntendedMovement =
    .triggerAbsent := by decide
example : assess green .greenPermission = .applies ∧
    assess green .proceedInOrderOnRelease = .applies := by decide
@[legal_auxiliary "用于边界示例的黄灯亮时已越线场景常量"]
private def alreadyAcrossAtYellow : SignalFacts :=
  { yellow with
    position := .pastStopLine
    positionAtYellowOnset := .pastStopLine }

example : assess alreadyAcrossAtYellow .yellowContinuation = .applies ∧
    assess alreadyAcrossAtYellow .proceedInOrderOnRelease = .triggerAbsent := by decide
example : assess { yellow with position := .pastStopLine } .yellowContinuation =
    .triggerAbsent := by decide
example : assess yellow .yellowContinuation = .triggerAbsent ∧
    assess yellow .stopInOrderOutsideStopLine = .unknownFacts := by decide
example : assess { yellow with
    position := .outsideJunctionWithoutStopLine
    positionAtYellowOnset := .outsideJunctionWithoutStopLine } .yellowContinuation =
    .unknownFacts := by decide
example : assess { red with rightTurnDoesNotObstructReleasedTraffic := .no } .redProhibition =
    .applies ∧
    assess { red with rightTurnDoesNotObstructReleasedTraffic := .no } .stopInOrderOutsideStopLine =
    .applies := by decide
example : assess { red with
    position := .outsideJunctionWithoutStopLine
    rightTurnDoesNotObstructReleasedTraffic := .no } .stopInOrderOutsideJunction = .applies := by decide
example : assess { red with
    position := .pastStopLine
    rightTurnDoesNotObstructReleasedTraffic := .no } .stopInOrderOutsideStopLine = .triggerAbsent := by decide
example : assess red .redRightPermission = .applies ∧
    assess red .waitBehindLeadVehicleOnRightTurn = .applies ∧
    assess red .proceedInOrderOnRelease = .triggerAbsent := by decide
example : assess { red with rightTurnDoesNotObstructReleasedTraffic := .unknown }
    .redRightPermission = .unknownFacts := by decide
@[legal_auxiliary "用于边界示例的红色方向指示灯场景常量"]
private def relevantRedArrow : SignalFacts :=
  { red with junction := { junction with
      signalIndication := .red .directionalStop
      directionIndicatorLightsPresent := .yes } }

example : assess relevantRedArrow .redRightPermission = .triggerAbsent ∧
    assess relevantRedArrow .redProhibition = .applies ∧
    assess relevantRedArrow .stopInOrderOutsideStopLine = .applies ∧
    assess relevantRedArrow .yieldRightTurnToOpposingLeft = .triggerAbsent := by decide
example : assess { red with leadVehicleWaitingInSameLane := .no }
    .waitBehindLeadVehicleOnRightTurn = .triggerAbsent := by decide
example : assess { red with junction := { junction with signalIndication := .red .unknown } }
    .redRightPermission = .unknownFacts := by decide
example : assess red .yieldRightTurnToOpposingLeft = .applies ∧
    RoadTrafficJunction.assess junction .rightTurnYieldToOpposingLeft = .triggerAbsent := by decide
example : assess { red with junction := { junction with directionIndicatorLightsPresent := .yes } }
    .yieldRightTurnToOpposingLeft = .reviewInterpretation := by decide

@[legal_auxiliary "用于边界示例的无灯控路口场景常量"]
private def unsignalized : SignalFacts :=
  { red with junction := { junction with
      control := ⟨.absent, .no, .absent, .no⟩
      signalIndication := .noGoverningIndication } }

example : assess unsignalized .yieldRightTurnToOpposingLeft = .triggerAbsent ∧
    RoadTrafficJunction.assess unsignalized.junction .rightTurnYieldToOpposingLeft = .applies := by decide
example : assess { green with junction := { green.junction with
    control := { green.junction.control with officerDirectsHere := .yes } } }
    .greenPermission = .reviewOfficerDirection := by decide

end CnLaw.Semantics.RoadTrafficSignal
