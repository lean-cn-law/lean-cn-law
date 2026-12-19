import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Semantics.Administrative.RoadTraffic.JunctionReferences

/-! Motor-vehicle junction duties in Road Traffic Safety Law Art. 38 and its
Implementing Regulations Arts. 38(1)(1), 51(2), 51(3), 51(7) first sentence,
and 52. The junction-specific comparison also covers Law Art. 44. The inputs describe one approach
and the same manoeuvre and time. Other duties require separate assessment. -/

namespace CnLaw.Semantics.RoadTrafficJunction

open RoadTrafficBorrowing (Fact)
open RoadTrafficJunctionReferences (art52InheritedItems?)

/-- Presence refers to the junction, and control is the classification for
the assessed passage. Use an unknown-control state for unresolved mixed or
defective controls, rather than inferring a classification from one approach. -/
@[legal_auxiliary "跨模块共享的交通设施存在与控制状态观测枚举，用于区分无设施、存在未控、控制未知与有效控制"]
inductive DeviceStatus where
  | absent
  | presentWithoutControl
  | presentControlUnknown
  | controls
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "从设施状态提取三值有效控制事实的纯辅助函数"]
def DeviceStatus.controlling : DeviceStatus → Fact
  | .absent | .presentWithoutControl => .no
  | .controls => .yes
  | .presentControlUnknown | .unknown => .unknown

@[legal_auxiliary "从设施状态提取三值存在事实的纯辅助函数"]
def DeviceStatus.present : DeviceStatus → Fact
  | .absent => .no
  | .unknown => .unknown
  | _ => .yes

@[legal_model] structure ControlFacts where
  signalLights : DeviceStatus
  officerDirectsHere : Fact
  signsOrMarkings : DeviceStatus
  /-- Active flashing warning signals at the junction, separate from steady control.
  Use no only for junction-wide absence, and unknown for unresolved mixed coverage. -/
  flashingWarningSignalPresent : Fact
  deriving DecidableEq, Repr

@[legal_model] def ControlFacts.lightsControl (c : ControlFacts) : Fact :=
  c.signalLights.controlling

@[legal_model] def ControlFacts.signsOrMarkingsControl (c : ControlFacts) : Fact :=
  c.signsOrMarkings.controlling

@[legal_model] private def ControlFacts.hasDeviceDirection (c : ControlFacts) : Fact :=
  c.lightsControl.either (c.signsOrMarkingsControl.either c.flashingWarningSignalPresent)

@[legal_model, legal_non_action] inductive DirectionSource where
  | officer
  | trafficSignals
  | safeAndUnimpeded
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "通行依据未知状态用于三值认识边界"] DirectionSource.unknown

/-- Art. 38 of the Law selects the source of current direction. Known signals
include lights, signs and markings, with on-site police directions handled
separately. This does not decide the interaction of every applicable duty. -/
@[legal_model] def directionSource (c : ControlFacts) : DirectionSource :=
  match c.officerDirectsHere, c.hasDeviceDirection with
  | .yes, _ => .officer
  | .no, .yes => .trafficSignals
  | .no, .no => .safeAndUnimpeded
  | _, _ => .unknown

@[legal_model] def directionCitation : Loc :=
  ⟨Generated.RoadTrafficSafetyLaw.sec_38, "1", some 0⟩

@[legal_auxiliary "跨模块共享的路口行驶方向（直行/左转/右转）运动学观测枚举"]
inductive Movement where
  | straight
  | left
  | right
  | other
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "判断运动方向是否为左转的纯辅助函数"]
def Movement.isLeft : Movement → Fact
  | .left => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_auxiliary "判断运动方向是否为右转的纯辅助函数"]
def Movement.isRight : Movement → Fact
  | .right => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_auxiliary "判断运动方向是否为转弯的纯辅助函数"]
def Movement.isTurn : Movement → Fact
  | .left | .right => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_auxiliary "跨模块共享的红灯类型（圆屏/箭头指示）观测枚举"]
inductive RedSignalKind where
  | circular
  /-- A confirmed red direction indicator governing this movement. -/
  | directionalStop
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "跨模块共享的信号灯态观测枚举"]
inductive SignalIndication where
  | green
  | yellow
  | red (kind : RedSignalKind)
  | noGoverningIndication
  | other
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "判断信号灯态是否为绿灯的纯辅助函数"]
def SignalIndication.isGreen : SignalIndication → Fact
  | .green => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model] structure JunctionFacts where
  control : ControlFacts
  movement : Movement
  enteringRoundabout : Fact
  motorVehicleAlreadyInside : Fact
  night : Fact
  directionIndicatorLightsPresent : Fact
  straightVehicleEncountered : Fact
  pedestrianEncountered : Fact
  /-- The indication governing the vehicle and the assessed movement. -/
  signalIndication : SignalIndication
  releasedStraightVehicleOrPedestrian : Fact
  priorityPartyUnderSignControl : Fact
  vehicleApproachesFromRightRoad : Fact
  opposingVehicleTurnsLeft : Fact
  priorityVehicleEncountered : Fact
  deriving DecidableEq, Repr

@[legal_model] def JunctionFacts.directionIndicatorStatus (f : JunctionFacts) : Fact :=
  match f.signalIndication with
  | .red .directionalStop => .yes
  | _ => f.directionIndicatorLightsPresent

@[legal_model] def JunctionFacts.rightTurnAndOpposingLeft (f : JunctionFacts) : Fact :=
  f.movement.isRight.both f.opposingVehicleTurnsLeft

@[legal_model, legal_non_action] inductive Item51Duty where
  | yieldToMotorVehicleInRoundabout
  | turnLeftOfJunctionCentre
  | useTurnSignalWhenTurningLeft
  | useLowBeamsWhenTurningLeftAtNight
  deriving DecidableEq, Repr

@[legal_model] def Item51Duty.itemPath : Item51Duty → List Nat
  | .yieldToMotorVehicleInRoundabout => [1, 2]
  | _ => [1, 3]

@[legal_auxiliary "机动车路口规则分派标签，具体法条锚点与触发逻辑由 Rule.citation 与 assess 绑定"]
inductive Rule where
  | under51 (duty : Item51Duty)
  | inheritedBy52 (duty : Item51Duty)
  | signalJunctionYieldToStraightVehicle
  | signalJunctionYieldToPedestrian
  | yieldToPriorityPartyUnderSignControl
  | stopAndLookBeforeEntry
  | yieldToVehicleFromRightRoad
  | noLightOrOfficerYieldToStraightVehicle
  | rightTurnYieldToOpposingLeft
  | greenSignalDoNotObstructReleasedTraffic
  | followJunctionControl
  | slowAtJunctionWithoutDevicesOrOfficer
  | yieldToPedestrianAtJunctionWithoutDevicesOrOfficer
  | yieldToPriorityVehicleAtJunctionWithoutDevicesOrOfficer
  deriving DecidableEq, Repr

@[legal_model] def Rule.citation : Rule → Option TextPosition
  | .under51 duty => TextPosition.ofPath? Generated.corpusDigest?
      Generated.RoadTrafficSafetyLawImpl.sec_51 duty.itemPath
  | .inheritedBy52 duty => do
    let items ← art52InheritedItems?
    items.find? (fun item => item.path == duty.itemPath)
  | .signalJunctionYieldToStraightVehicle | .signalJunctionYieldToPedestrian =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_51 [1, 7]
  | .yieldToPriorityPartyUnderSignControl =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_52 [1, 1]
  | .stopAndLookBeforeEntry | .yieldToVehicleFromRightRoad =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_52 [1, 2]
  | .noLightOrOfficerYieldToStraightVehicle =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_52 [1, 3]
  | .rightTurnYieldToOpposingLeft =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_52 [1, 4]
  | .greenSignalDoNotObstructReleasedTraffic =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_38 [1, 1]
  | .followJunctionControl | .slowAtJunctionWithoutDevicesOrOfficer |
    .yieldToPedestrianAtJunctionWithoutDevicesOrOfficer | .yieldToPriorityVehicleAtJunctionWithoutDevicesOrOfficer =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_44 [1]

/-- Shared opening condition of Regulations Arts. 52 and 69. -/
@[legal_model] def noLightOrOfficerGate (c : ControlFacts) : Fact :=
  let warningScope := match c.flashingWarningSignalPresent with
    | .no => Fact.yes
    | _ => Fact.unknown
  c.lightsControl.negate.both (c.officerDirectsHere.negate.both warningScope)

-- Article 52 tests control. The narrower fallback in Law Art. 44 tests
-- absence of the listed devices at the junction and relevant police direction.
@[legal_model] private def article52NoSignsGate (c : ControlFacts) : Fact :=
  (noLightOrOfficerGate c).both c.signsOrMarkingsControl.negate

@[legal_model] private def article44NoDevicesGate (c : ControlFacts) : Fact :=
  c.signalLights.present.negate.both
    (c.signsOrMarkings.present.negate.both (c.officerDirectsHere.negate.both c.flashingWarningSignalPresent.negate))

@[legal_model] private def item51Trigger (f : JunctionFacts) : Item51Duty → Fact
  | .yieldToMotorVehicleInRoundabout =>
    f.enteringRoundabout.both f.motorVehicleAlreadyInside
  | .turnLeftOfJunctionCentre | .useTurnSignalWhenTurningLeft => f.movement.isLeft
  | .useLowBeamsWhenTurningLeftAtNight => f.movement.isLeft.both f.night

@[legal_model] private def ruleTrigger (f : JunctionFacts) : Rule → Fact
  | .under51 duty => f.control.lightsControl.both (item51Trigger f duty)
  | .inheritedBy52 duty => (noLightOrOfficerGate f.control).both (item51Trigger f duty)
  | .signalJunctionYieldToStraightVehicle => f.control.lightsControl.both
      (f.directionIndicatorStatus.negate.both
        (f.movement.isTurn.both f.straightVehicleEncountered))
  | .signalJunctionYieldToPedestrian => f.control.lightsControl.both
      (f.directionIndicatorStatus.negate.both
        (f.movement.isTurn.both f.pedestrianEncountered))
  | .yieldToPriorityPartyUnderSignControl => (noLightOrOfficerGate f.control).both
      (f.control.signsOrMarkingsControl.both f.priorityPartyUnderSignControl)
  | .stopAndLookBeforeEntry => article52NoSignsGate f.control
  | .yieldToVehicleFromRightRoad => (article52NoSignsGate f.control).both f.vehicleApproachesFromRightRoad
  | .noLightOrOfficerYieldToStraightVehicle => (noLightOrOfficerGate f.control).both
      (f.movement.isTurn.both f.straightVehicleEncountered)
  | .rightTurnYieldToOpposingLeft => (noLightOrOfficerGate f.control).both
      f.rightTurnAndOpposingLeft
  | .greenSignalDoNotObstructReleasedTraffic => f.control.lightsControl.both
      (f.signalIndication.isGreen.both (f.movement.isTurn.both f.releasedStraightVehicleOrPedestrian))
  | .followJunctionControl => f.control.officerDirectsHere.either f.control.hasDeviceDirection
  | .slowAtJunctionWithoutDevicesOrOfficer => article44NoDevicesGate f.control
  | .yieldToPedestrianAtJunctionWithoutDevicesOrOfficer =>
    (article44NoDevicesGate f.control).both f.pedestrianEncountered
  | .yieldToPriorityVehicleAtJunctionWithoutDevicesOrOfficer =>
    (article44NoDevicesGate f.control).both f.priorityVehicleEncountered

@[legal_auxiliary "跨模块共享的路口规则评估结果枚举，含交警现场指挥与解释待核状态"]
inductive Assessment where
  | applies
  | triggerAbsent
  | unknownFacts
  | reviewOfficerDirection
  | reviewInterpretation
  deriving DecidableEq, Repr

@[legal_auxiliary "将规则触发事实与交警现场指挥状态合并为 Assessment 的通用门控辅助函数"]
def assessWithOfficer (trigger officer : Fact) : Assessment :=
  match trigger, officer with
  | .no, _ => .triggerAbsent
  | .unknown, _ | .yes, .unknown => .unknownFacts
  | .yes, .yes => .reviewOfficerDirection
  | .yes, .no => .applies

@[legal_model] private def item51LightingPending (f : JunctionFacts) : Item51Duty → Fact
  | .useTurnSignalWhenTurningLeft => f.movement.isRight
  | .useLowBeamsWhenTurningLeftAtNight => f.movement.isLeft.negate.both f.night
  | _ => .no

@[legal_model] private def assessItem51 (f : JunctionFacts) (gate : Fact) (d : Item51Duty) : Assessment :=
  let trigger := gate.both (item51Trigger f d)
  match gate.both (item51LightingPending f d), trigger with
  | .yes, _ => .reviewInterpretation
  | .unknown, .no => .unknownFacts
  | _, _ => assessWithOfficer trigger f.control.officerDirectsHere

/-- The signal rule's own trigger can be true while an officer directs the
same movement. Its interaction with that direction requires review. -/
@[legal_model] def assess (f : JunctionFacts) (r : Rule) : Assessment :=
  match r with
  | .under51 d => assessItem51 f f.control.lightsControl d
  | .inheritedBy52 d => assessItem51 f (noLightOrOfficerGate f.control) d
  | .followJunctionControl => assessWithOfficer (ruleTrigger f r) .no
  | _ => assessWithOfficer (ruleTrigger f r) f.control.officerDirectsHere

@[legal_source] def sourceLaw38 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 38, "1"⟩
  quotation := "车辆、行人应当按照交通信号通行；遇有交通警察现场指挥时，应当按照交通警察的指挥通行；在没有交通信号的道路上，应当在确保安全、畅通的原则下通行。"

@[legal_source] def sourceLaw44 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 44, "1"⟩
  quotation := "机动车通过交叉路口，应当按照交通信号灯、交通标志、交通标线或者交通警察的指挥通过；通过没有交通信号灯、交通标志、交通标线或者交通警察指挥的交叉路口时，应当减速慢行，并让行人和优先通行的车辆先行。"

@[legal_source] def sourceReg51 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 51, "1"⟩
  quotation := "机动车通过有交通信号灯控制的交叉路口，应当按照下列规定通行：(一)在划有导向车道的路口，按所需行进方向驶入导向车道；(二)准备进入环形路口的让已在路口内的机动车先行；(三)向左转弯时，靠路口中心点左侧转弯。转弯时开启转向灯，夜间行驶开启近光灯；(四)遇放行信号时，依次通过；(五)遇停止信号时，依次停在停止线以外。没有停止线的，停在路口以外；(六)向右转弯遇有同车道前车正在等候放行信号时，依次停车等候；(七)在没有方向指示信号灯的交叉路口，转弯的机动车让直行的车辆、行人先行。相对方向行驶的右转弯机动车让左转弯车辆先行。"

@[legal_source] def sourceReg52 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 52, "1"⟩
  quotation := "机动车通过没有交通信号灯控制也没有交通警察指挥的交叉路口，除应当遵守第五十一条第(二)项、第(三)项的规定外，还应当遵守下列规定：(一)有交通标志、标线控制的，让优先通行的一方先行；(二)没有交通标志、标线控制的，在进入路口前停车瞭望，让右方道路的来车先行；(三)转弯的机动车让直行的车辆先行；(四)相对方向行驶的右转弯的机动车让左转弯的车辆先行。"

@[legal_model] def junctionModelBinding :
    LegalModel ((ControlFacts → DirectionSource) × Loc × (JunctionFacts → Rule → Assessment) ×
      (Rule → Option TextPosition) × (ControlFacts → Fact)) :=
  ⟨{ source := sourceLaw38
     methods := [.literal, .systematic]
     conclusion := "综合评估法38通行依据顺位、法44路口遵从与无设备减速让行，以及条例38(1)(1)、51(2)(3)(7)与52各项机动车路口通行义务。"
     scopeNote := "逐条独立评估同一来向同一时刻之触发条件；交警现场指挥与灯控/灯光解释待核情形显式保留审查状态。"
     supporting :=
       [⟨sourceLaw44, .relatedProvision, "法44规定机动车通过交叉路口的遵从义务及无设备/无指挥时的减速与让行义务。"⟩,
        ⟨sourceReg51, .relatedProvision, "条例51规定有信号灯控制交叉路口的环岛、左转及转弯让行义务。"⟩,
        ⟨sourceReg52, .relatedProvision, "条例52规定无灯无交警交叉路口的援引义务及标志、让右、转弯与对向左转规则。"⟩]
     externalFacts := ["各设施存在与控制状态、交警现场指挥、行驶方向、环岛/夜间/会车与行人相遇事实。"] },
   (directionSource, directionCitation, assess, Rule.citation, noLightOrOfficerGate)⟩

@[legal_model] def directionSourceScope : LegalModel (List DirectionSource) :=
  ⟨{ source := sourceLaw38
     methods := [.literal]
     conclusion := "法第38条依次确立交通警察现场指挥、交通信号及安全畅通原则三类通行依据。"
     scopeNote := "仅对应法第38条三项明列依据。" },
   [.officer, .trafficSignals, .safeAndUnimpeded]⟩

@[legal_model] def directionSourceMapping : LegalModel.EnumerationMapping directionSourceScope :=
  { entries :=
      [("交通警察现场指挥", [.officer]),
       ("交通信号", [.trafficSignals]),
       ("确保安全、畅通的原则", [.safeAndUnimpeded])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def item51DutyScope : LegalModel (List Item51Duty) :=
  ⟨{ source := sourceReg51
     methods := [.literal]
     conclusion := "条例第51条第(二)(三)项明列环岛让行、靠中心点左侧左转、开启转向灯及夜间开启近光灯四项义务。"
     scopeNote := "同时为第52条援引之基础义务集合。" },
   [.yieldToMotorVehicleInRoundabout, .turnLeftOfJunctionCentre,
    .useTurnSignalWhenTurningLeft, .useLowBeamsWhenTurningLeftAtNight]⟩

@[legal_model] def item51DutyMapping : LegalModel.EnumerationMapping item51DutyScope :=
  { entries :=
      [("让已在路口内的机动车先行", [.yieldToMotorVehicleInRoundabout]),
       ("靠路口中心点左侧转弯", [.turnLeftOfJunctionCentre]),
       ("开启转向灯", [.useTurnSignalWhenTurningLeft]),
       ("夜间行驶开启近光灯", [.useLowBeamsWhenTurningLeftAtNight])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem direction_citation_in_force : directionCitation.inForce = true := by decide

theorem officer_selects_direction (c : ControlFacts) (h : c.officerDirectsHere = .yes) :
    directionSource c = .officer := by
  simp [directionSource, h]

theorem article52_excluded_by_lights (f : JunctionFacts) (d : Item51Duty)
    (lights : f.control.lightsControl = .yes) :
    assess f (.inheritedBy52 d) = .triggerAbsent ∧
      assess f .noLightOrOfficerYieldToStraightVehicle = .triggerAbsent := by
  simp [assess, assessItem51, item51LightingPending, assessWithOfficer, ruleTrigger, noLightOrOfficerGate, lights, Fact.negate, Fact.both]

theorem article52_excluded_by_officer (f : JunctionFacts) (d : Item51Duty)
    (officer : f.control.officerDirectsHere = .yes) :
    assess f (.inheritedBy52 d) = .triggerAbsent ∧
      assess f .noLightOrOfficerYieldToStraightVehicle = .triggerAbsent := by
  cases lights : f.control.lightsControl <;> cases warning : f.control.flashingWarningSignalPresent <;>
    simp [assess, assessItem51, item51LightingPending, assessWithOfficer, ruleTrigger, noLightOrOfficerGate, officer, lights, warning, Fact.negate, Fact.both]

theorem roundabout_yield_preserved_between_regimes (f : JunctionFacts)
    (noOfficer : f.control.officerDirectsHere = .no) (noWarning : f.control.flashingWarningSignalPresent = .no)
    (entering : f.enteringRoundabout = .yes)
    (occupied : f.motorVehicleAlreadyInside = .yes) :
    assess { f with control := { f.control with signalLights := .controls } }
        (.under51 .yieldToMotorVehicleInRoundabout) = .applies ∧
    assess { f with control := { f.control with signalLights := .absent } }
        (.inheritedBy52 .yieldToMotorVehicleInRoundabout) = .applies := by
  simp [assess, assessItem51, item51LightingPending, assessWithOfficer, item51Trigger, noLightOrOfficerGate, noOfficer, noWarning, entering, occupied,
    Fact.negate, Fact.both, ControlFacts.lightsControl, DeviceStatus.controlling]

theorem rule_citations_resolve (r : Rule) : r.citation.isSome = true := by
  cases r with
  | under51 d => cases d <;> decide
  | inheritedBy52 d => cases d <;> decide +kernel
  | _ => decide

theorem inherited_duties_pin_the_exact_items :
    (Rule.citation (.inheritedBy52 .yieldToMotorVehicleInRoundabout)).map TextPosition.path =
      some [1, 2] ∧
    (Rule.citation (.inheritedBy52 .turnLeftOfJunctionCentre)).map TextPosition.path = some [1, 3] ∧
    (Rule.citation (.inheritedBy52 .useTurnSignalWhenTurningLeft)).map TextPosition.path = some [1, 3] ∧
    (Rule.citation (.inheritedBy52 .useLowBeamsWhenTurningLeftAtNight)).map TextPosition.path =
      some [1, 3] := by decide +kernel

theorem article52_direct_duties_pin_their_items :
    (Rule.citation .yieldToPriorityPartyUnderSignControl).map TextPosition.path = some [1, 1] ∧
    (Rule.citation .stopAndLookBeforeEntry).map TextPosition.path = some [1, 2] ∧
    (Rule.citation .yieldToVehicleFromRightRoad).map TextPosition.path = some [1, 2] ∧
    (Rule.citation .noLightOrOfficerYieldToStraightVehicle).map TextPosition.path = some [1, 3] ∧
    (Rule.citation .rightTurnYieldToOpposingLeft).map TextPosition.path = some [1, 4] := by decide

theorem article44_uncontrolled_also_requires_stop_look (f : JunctionFacts)
    (lights : f.control.signalLights = .absent) (signs : f.control.signsOrMarkings = .absent)
    (officer : f.control.officerDirectsHere = .no) (noWarning : f.control.flashingWarningSignalPresent = .no) :
    assess f .slowAtJunctionWithoutDevicesOrOfficer = .applies ∧
      assess f .stopAndLookBeforeEntry = .applies := by
  simp [assess, assessWithOfficer, ruleTrigger, article44NoDevicesGate, article52NoSignsGate, noLightOrOfficerGate,
    lights, signs, officer, noWarning, ControlFacts.lightsControl, ControlFacts.signsOrMarkingsControl,
    DeviceStatus.present, DeviceStatus.controlling, Fact.negate, Fact.both]

theorem sign_control_blocks_item_two (f : JunctionFacts)
    (signs : f.control.signsOrMarkingsControl = .yes) :
    assess f .stopAndLookBeforeEntry = .triggerAbsent ∧
      assess f .yieldToVehicleFromRightRoad = .triggerAbsent := by
  cases h : noLightOrOfficerGate f.control <;>
    simp [assess, assessWithOfficer, ruleTrigger, article52NoSignsGate, h, signs, Fact.negate, Fact.both]

theorem opposing_left_yield_independent_of_sign_control (f : JunctionFacts)
    (lights : f.control.lightsControl = .no) (officer : f.control.officerDirectsHere = .no)
    (noWarning : f.control.flashingWarningSignalPresent = .no) (right : f.movement = .right) (opposing : f.opposingVehicleTurnsLeft = .yes) :
    assess f .rightTurnYieldToOpposingLeft = .applies := by
  simp [assess, assessWithOfficer, ruleTrigger, noLightOrOfficerGate, lights, officer, noWarning, right, opposing,
    JunctionFacts.rightTurnAndOpposingLeft, Movement.isRight, Fact.negate, Fact.both]

@[legal_auxiliary "用于边界示例的有信号灯路口场景常量"]
private def signalJunction : JunctionFacts :=
  { control := ⟨.controls, .no, .absent, .no⟩
    movement := .left
    enteringRoundabout := .no
    motorVehicleAlreadyInside := .no
    night := .yes
    directionIndicatorLightsPresent := .no
    straightVehicleEncountered := .yes
    pedestrianEncountered := .yes
    signalIndication := .green
    releasedStraightVehicleOrPedestrian := .yes
    priorityPartyUnderSignControl := .no
    vehicleApproachesFromRightRoad := .no
    opposingVehicleTurnsLeft := .no
    priorityVehicleEncountered := .no }

@[legal_auxiliary "用于边界示例的无信号无标志路口场景常量"]
private def unsignedJunction : JunctionFacts :=
  { signalJunction with
    control := ⟨.absent, .no, .absent, .no⟩
    signalIndication := .noGoverningIndication
    releasedStraightVehicleOrPedestrian := .no }

example : directionSource signalJunction.control = .trafficSignals := by decide
example : directionSource unsignedJunction.control = .safeAndUnimpeded := by decide
example : directionSource { unsignedJunction.control with signsOrMarkings := .controls } =
    .trafficSignals := by decide
example : assess signalJunction (.under51 .turnLeftOfJunctionCentre) = .applies ∧
    assess signalJunction (.under51 .useTurnSignalWhenTurningLeft) = .applies ∧
    assess signalJunction (.under51 .useLowBeamsWhenTurningLeftAtNight) = .applies := by decide
example : assess unsignedJunction (.inheritedBy52 .turnLeftOfJunctionCentre) = .applies ∧
    assess unsignedJunction (.inheritedBy52 .useTurnSignalWhenTurningLeft) = .applies ∧
    assess unsignedJunction (.inheritedBy52 .useLowBeamsWhenTurningLeftAtNight) = .applies := by decide
example : assess { signalJunction with night := .no } (.under51 .useLowBeamsWhenTurningLeftAtNight) =
    .triggerAbsent := by decide
example : assess { signalJunction with movement := .right } (.under51 .useTurnSignalWhenTurningLeft) =
    .reviewInterpretation := by decide
example : assess { unsignedJunction with movement := .straight }
    (.inheritedBy52 .useLowBeamsWhenTurningLeftAtNight) = .reviewInterpretation := by decide
example : assess { unsignedJunction with control := ⟨.absent, .no, .absent, .yes⟩ }
    .followJunctionControl = .applies ∧
    assess { unsignedJunction with control := ⟨.absent, .no, .absent, .yes⟩ }
      .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent ∧
    assess { unsignedJunction with control := ⟨.absent, .no, .absent, .yes⟩ }
      .stopAndLookBeforeEntry = .unknownFacts := by decide
example : assess { signalJunction with enteringRoundabout := .yes }
    (.under51 .yieldToMotorVehicleInRoundabout) = .triggerAbsent := by decide
example : assess signalJunction .signalJunctionYieldToStraightVehicle = .applies ∧
    assess signalJunction .signalJunctionYieldToPedestrian = .applies := by decide
example : assess { signalJunction with directionIndicatorLightsPresent := .yes }
    .signalJunctionYieldToStraightVehicle = .triggerAbsent ∧
    assess { signalJunction with directionIndicatorLightsPresent := .yes }
      .greenSignalDoNotObstructReleasedTraffic = .applies := by decide
example : assess { unsignedJunction with control := ⟨.absent, .no, .controls, .no⟩ }
    .noLightOrOfficerYieldToStraightVehicle = .applies := by decide
example : assess { signalJunction with
    control := ⟨.controls, .yes, .absent, .no⟩
    enteringRoundabout := .yes
    motorVehicleAlreadyInside := .yes }
    (.under51 .yieldToMotorVehicleInRoundabout) = .reviewOfficerDirection := by decide
example : assess { unsignedJunction with
    control := ⟨.absent, .no, .controls, .no⟩
    enteringRoundabout := .yes
    motorVehicleAlreadyInside := .yes }
    (.inheritedBy52 .yieldToMotorVehicleInRoundabout) = .applies := by decide
example : assess { signalJunction with control := ⟨.controls, .yes, .absent, .no⟩ }
    (.under51 .turnLeftOfJunctionCentre) = .reviewOfficerDirection := by decide
example : assess { unsignedJunction with control := ⟨.absent, .yes, .absent, .no⟩ }
    .noLightOrOfficerYieldToStraightVehicle = .triggerAbsent := by decide
example : assess { unsignedJunction with control := ⟨.absent, .unknown, .absent, .no⟩ }
    .noLightOrOfficerYieldToStraightVehicle = .unknownFacts := by decide
example : assess { unsignedJunction with control := ⟨.unknown, .no, .absent, .no⟩ }
    .noLightOrOfficerYieldToStraightVehicle = .unknownFacts := by decide
example : directionSource ⟨.unknown, .no, .absent, .no⟩ = .unknown := by decide

@[legal_auxiliary "用于边界示例的有标志控制路口场景常量"]
private def signedJunction : JunctionFacts :=
  { unsignedJunction with
    control := ⟨.absent, .no, .controls, .no⟩
    priorityPartyUnderSignControl := .yes
    vehicleApproachesFromRightRoad := .yes }

example : assess signedJunction .followJunctionControl = .applies ∧
    assess signedJunction .yieldToPriorityPartyUnderSignControl = .applies ∧
    assess signedJunction .yieldToVehicleFromRightRoad = .triggerAbsent ∧
    assess signedJunction .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent := by decide
example : assess { signedJunction with priorityPartyUnderSignControl := .unknown }
    .yieldToPriorityPartyUnderSignControl = .unknownFacts := by decide

example : assess unsignedJunction .stopAndLookBeforeEntry = .applies ∧
    assess unsignedJunction .yieldToVehicleFromRightRoad = .triggerAbsent := by decide
example : assess { unsignedJunction with control := ⟨.absent, .no, .presentWithoutControl, .no⟩ }
    .stopAndLookBeforeEntry = .applies ∧
    assess { unsignedJunction with control := ⟨.absent, .no, .presentWithoutControl, .no⟩ }
      .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent := by decide
example : assess { unsignedJunction with control := ⟨.presentWithoutControl, .no, .absent, .no⟩ }
    .stopAndLookBeforeEntry = .applies ∧
    assess { unsignedJunction with control := ⟨.presentWithoutControl, .no, .absent, .no⟩ }
      .slowAtJunctionWithoutDevicesOrOfficer = .triggerAbsent := by decide
example : assess { unsignedJunction with control := ⟨.absent, .no, .presentControlUnknown, .no⟩ }
    .stopAndLookBeforeEntry = .unknownFacts := by decide

example : assess { unsignedJunction with
    movement := .straight
    vehicleApproachesFromRightRoad := .yes } .yieldToVehicleFromRightRoad = .applies := by decide
example : assess { unsignedJunction with vehicleApproachesFromRightRoad := .unknown }
    .yieldToVehicleFromRightRoad = .unknownFacts := by decide

@[legal_auxiliary "用于边界示例的多项义务并存路口场景常量"]
private def overlappingDuties : JunctionFacts :=
  { unsignedJunction with
    movement := .right
    vehicleApproachesFromRightRoad := .yes
    opposingVehicleTurnsLeft := .yes
    priorityVehicleEncountered := .yes }

-- These inputs can describe distinct affected road users in the same junction.
example : assess overlappingDuties .yieldToVehicleFromRightRoad = .applies ∧
    assess overlappingDuties .noLightOrOfficerYieldToStraightVehicle = .applies ∧
    assess overlappingDuties .rightTurnYieldToOpposingLeft = .applies ∧
    assess overlappingDuties .yieldToPedestrianAtJunctionWithoutDevicesOrOfficer = .applies ∧
    assess overlappingDuties .yieldToPriorityVehicleAtJunctionWithoutDevicesOrOfficer = .applies := by decide
example : assess { signedJunction with
    movement := .right
    opposingVehicleTurnsLeft := .yes } .rightTurnYieldToOpposingLeft = .applies := by decide
example : assess { overlappingDuties with movement := .left } .rightTurnYieldToOpposingLeft =
    .triggerAbsent := by decide
example : assess { overlappingDuties with opposingVehicleTurnsLeft := .no } .rightTurnYieldToOpposingLeft =
    .triggerAbsent := by decide
example : assess { overlappingDuties with control := ⟨.absent, .yes, .absent, .no⟩ }
    .followJunctionControl = .applies ∧
    assess { overlappingDuties with control := ⟨.absent, .yes, .absent, .no⟩ }
      .rightTurnYieldToOpposingLeft = .triggerAbsent := by decide

end CnLaw.Semantics.RoadTrafficJunction
