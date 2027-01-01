import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Law Art. 43. The assessed vehicle is a motor vehicle travelling on a road.
The following-distance clause concerns a motor vehicle ahead in the same lane.
The four overtaking restrictions are assessed for the contemplated overtaking
manoeuvre. Braking adequacy is a separate scene fact. -/

namespace CnLaw.Semantics.RoadTrafficFollowing

open RoadTrafficBorrowing (Fact)

@[legal_model] structure FollowingFacts where
  /-- The assessed motor vehicle follows a motor vehicle in the same lane. -/
  followingMotorVehicleInSameLane : Fact
  /-- Suffices for emergency braking in the actual situation. -/
  sufficientForEmergencyBraking : Fact

@[legal_auxiliary "同车道跟车安全距离评估结果枚举"] inductive DistanceAssessment where
  | dutyAbsent
  | satisfied
  | insufficient
  | unknownFacts
  deriving DecidableEq, Repr

@[legal_model] def assessDistance (f : FollowingFacts) : DistanceAssessment :=
  match f.followingMotorVehicleInSameLane, f.sufficientForEmergencyBraking with
  | .no, _ => .dutyAbsent
  | .yes, .yes => .satisfied
  | .yes, .no => .insufficient
  | _, _ => .unknownFacts

/-- A distance threshold established independently for this scene. Art. 43
does not provide a universal threshold. Both inputs are in millimetres. -/
@[legal_model] def gapAdequacy (measuredMm requiredMm : Option Nat) : Fact :=
  match measuredMm, requiredMm with
  | some measured, some required => if required ≤ measured then .yes else .no
  | _, _ => .unknown

@[legal_auxiliary "道交法第43条安全距离条文定位辅助函数"] def distanceCitation : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_43 [1]

@[legal_model, legal_non_action] inductive LeadManoeuvre where
  | leftTurn
  | uTurn
  | overtaking
  | otherOrAbsent
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "前车非列举动作情形用于排除第43条第1项"] LeadManoeuvre.otherOrAbsent
attribute [legal_auxiliary "前车动作未知时的三值认识边界"] LeadManoeuvre.unknown

@[legal_model] private def LeadManoeuvre.prohibits : LeadManoeuvre → Fact
  | .leftTurn | .uTurn | .overtaking => .yes
  | .otherOrAbsent => .no
  | .unknown => .unknown

@[legal_model, legal_non_action] inductive LeadVehicle where
  | police
  | fire
  | ambulance
  | engineeringRescue
  | otherOrAbsent
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "前车非四类特种车辆情形用于排除第43条第3项"] LeadVehicle.otherOrAbsent
attribute [legal_auxiliary "前车特种车辆属性未知时的三值认识边界"] LeadVehicle.unknown

@[legal_model] private def LeadVehicle.listed : LeadVehicle → Fact
  | .police | .fire | .ambulance | .engineeringRescue => .yes
  | .otherOrAbsent => .no
  | .unknown => .unknown

@[legal_model, legal_non_action] inductive Location where
  | railwayCrossing
  | junction
  | narrowBridge
  | bend
  | steepSlope
  | tunnel
  | crosswalk
  | busyUrbanSegment
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非列举禁超车地点用于排除第43条第4项列举情形"] Location.other
attribute [legal_auxiliary "超车地点类别未知时的三值认识边界"] Location.unknown

@[legal_model] private def Location.listed : Location → Fact
  | .railwayCrossing | .junction | .narrowBridge | .bend | .steepSlope | .tunnel |
    .crosswalk | .busyUrbanSegment => .yes
  | .other => .no
  | .unknown => .unknown

/-- Facts for the intended overtaking manoeuvre and its target. The location
is a known listed case, or "other" once no listed case applies. If a location
has not been resolved, use "unknown". -/
@[legal_model] structure OvertakingFacts where
  leadManoeuvre : LeadManoeuvre
  oncomingMeetingPossible : Fact
  leadVehicle : LeadVehicle
  leadPerformingEmergencyTask : Fact
  location : Location
  otherSiteWithoutPassingConditions : Fact

@[legal_auxiliary "道交法第43条四项禁止超车情形分派标签"] inductive Prohibition where
  | precedingVehicleManoeuvre
  | possibleOncomingMeeting
  | precedingEmergencyVehicle
  | unsafeLocation
  deriving DecidableEq, Repr

@[legal_auxiliary "道交法第43条四项禁超车条文定位辅助函数"] def Prohibition.citation (r : Prohibition) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_43
    (match r with
     | .precedingVehicleManoeuvre => [1, 1]
     | .possibleOncomingMeeting => [1, 2]
     | .precedingEmergencyVehicle => [1, 3]
     | .unsafeLocation => [1, 4])

@[legal_model] def prohibitionTrigger (f : OvertakingFacts) : Prohibition → Fact
  | .precedingVehicleManoeuvre => f.leadManoeuvre.prohibits
  | .possibleOncomingMeeting => f.oncomingMeetingPossible
  | .precedingEmergencyVehicle => f.leadVehicle.listed.both f.leadPerformingEmergencyTask
  | .unsafeLocation => f.location.listed.either f.otherSiteWithoutPassingConditions

/-- A yes means Article 43 prohibits the contemplated manoeuvre. A no
only clears the modeled Article 43 grounds. Other rules can still apply. -/
@[legal_model] def overtakingProhibited (f : OvertakingFacts) : Fact :=
  (prohibitionTrigger f .precedingVehicleManoeuvre).either <|
    (prohibitionTrigger f .possibleOncomingMeeting).either <|
    (prohibitionTrigger f .precedingEmergencyVehicle).either (prohibitionTrigger f .unsafeLocation)

@[legal_auxiliary "验证道交法第43条条文定位路径可解析"] theorem law43_citations_resolve (r : Prohibition) :
    distanceCitation.isSome = true ∧ r.citation.isSome = true := by
  cases r <;> decide

theorem distance_insufficient_iff (f : FollowingFacts) :
    assessDistance f = .insufficient ↔
      f.followingMotorVehicleInSameLane = .yes ∧ f.sufficientForEmergencyBraking = .no := by
  cases h : f.followingMotorVehicleInSameLane <;> cases g : f.sufficientForEmergencyBraking <;>
    simp [assessDistance, h, g]

theorem measured_gap_at_or_above_iff (measured required : Nat) :
    gapAdequacy (some measured) (some required) = .yes ↔ required ≤ measured := by
  simp [gapAdequacy]

theorem oncoming_meeting_suffices (f : OvertakingFacts) (h : f.oncomingMeetingPossible = .yes) :
    overtakingProhibited f = .yes := by
  cases first : f.leadManoeuvre.prohibits <;>
    simp [overtakingProhibited, prohibitionTrigger, first, h, Fact.either, Fact.both, Fact.negate]

theorem emergency_task_is_required_for_item_three (f : OvertakingFacts)
    (h : f.leadPerformingEmergencyTask = .no) :
    prohibitionTrigger f .precedingEmergencyVehicle = .no := by
  cases vehicle : f.leadVehicle.listed <;> simp [prohibitionTrigger, h, vehicle, Fact.both]

@[legal_auxiliary "无禁超车事由基准示例常量"] private def clear : OvertakingFacts :=
  ⟨.otherOrAbsent, .no, .otherOrAbsent, .no, .other, .no⟩

example : assessDistance ⟨.yes, gapAdequacy (some 11999) (some 12000)⟩ = .insufficient ∧
    assessDistance ⟨.yes, gapAdequacy (some 12000) (some 12000)⟩ = .satisfied ∧
    assessDistance ⟨.yes, gapAdequacy (some 12001) (some 12000)⟩ = .satisfied ∧
    assessDistance ⟨.yes, gapAdequacy (some 12000) none⟩ = .unknownFacts ∧
    assessDistance ⟨.no, .no⟩ = .dutyAbsent ∧
    assessDistance ⟨.unknown, .yes⟩ = .unknownFacts := by decide

example : overtakingProhibited { clear with leadManoeuvre := .leftTurn } = .yes ∧
    overtakingProhibited { clear with leadManoeuvre := .uTurn } = .yes ∧
    overtakingProhibited { clear with leadManoeuvre := .overtaking } = .yes ∧
    overtakingProhibited { clear with oncomingMeetingPossible := .yes } = .yes ∧
    overtakingProhibited { clear with oncomingMeetingPossible := .unknown } = .unknown ∧
    overtakingProhibited clear = .no := by decide

@[legal_auxiliary "特种车辆执行紧急任务示例构造函数"] private def emergency (vehicle : LeadVehicle) : OvertakingFacts :=
  { clear with
    leadVehicle := vehicle
    leadPerformingEmergencyTask := .yes }

example : overtakingProhibited (emergency .police) = .yes ∧
    overtakingProhibited (emergency .fire) = .yes ∧
    overtakingProhibited (emergency .ambulance) = .yes ∧
    overtakingProhibited (emergency .engineeringRescue) = .yes ∧
    overtakingProhibited (emergency .otherOrAbsent) = .no ∧
    overtakingProhibited { (emergency .police) with leadPerformingEmergencyTask := .unknown } = .unknown :=
  by decide

example : overtakingProhibited { clear with location := .railwayCrossing } = .yes ∧
    overtakingProhibited { clear with location := .junction } = .yes ∧
    overtakingProhibited { clear with location := .narrowBridge } = .yes ∧
    overtakingProhibited { clear with location := .bend } = .yes ∧
    overtakingProhibited { clear with location := .steepSlope } = .yes ∧
    overtakingProhibited { clear with location := .tunnel } = .yes ∧
    overtakingProhibited { clear with location := .crosswalk } = .yes ∧
    overtakingProhibited { clear with location := .busyUrbanSegment } = .yes ∧
    overtakingProhibited { clear with otherSiteWithoutPassingConditions := .yes } = .yes ∧
    overtakingProhibited { clear with location := .unknown } = .unknown := by decide

@[legal_source] def sourceLaw43 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 43, "1"⟩
  quotation := "同车道行驶的机动车，后车应当与前车保持足以采取紧急制动措施的安全距离。有下列情形之一的，不得超车：\n（一）前车正在左转弯、掉头、超车的；\n（二）与对面来车有会车可能的；\n（三）前车为执行紧急任务的警车、消防车、救护车、工程救险车的；\n（四）行经铁路道口、交叉路口、窄桥、弯道、陡坡、隧道、人行横道、市区交通流量大的路段等没有超车条件的。"

@[legal_model] def law43ModelBinding :
    LegalModel ((FollowingFacts → DistanceAssessment) × (Option Nat → Option Nat → Fact) ×
      (OvertakingFacts → Prohibition → Fact) × (OvertakingFacts → Fact)) :=
  ⟨{ source := sourceLaw43
     methods := [.literal]
     conclusion := "道交法第43条规定同车道跟车保持足以采取紧急制动措施的安全距离以及四项禁止超车情形。"
     scopeNote := "第43条不设定统一跟车距离数值，安全距离阈值作为场景事实输入；否定超车禁止仅排除本条四项事由。"
     externalFacts := ["同车道跟车事实、紧急制动距离充足性、前车动作与特种车辆执行任务状态、会车可能及路段条件。"] },
   (assessDistance, gapAdequacy, prohibitionTrigger, overtakingProhibited)⟩

/-- Article 43(1)(2) concerns a possible meeting, even before the vehicles meet. -/
@[legal_model] def oncomingScope : LegalModel (List Prohibition) :=
  ⟨law43ModelBinding.reading, [.possibleOncomingMeeting]⟩

@[legal_model] def oncomingMapping : LegalModel.EnumerationMapping oncomingScope :=
  oncomingScope.mapSingle "（二）与对面来车有会车可能的"

@[legal_model] def leadManoeuvreScope : LegalModel (List LeadManoeuvre) :=
  ⟨law43ModelBinding.reading, [.leftTurn, .uTurn, .overtaking]⟩

@[legal_model] def leadManoeuvreMapping : LegalModel.EnumerationMapping leadManoeuvreScope :=
  { entries :=
      [("左转弯", [.leftTurn]),
       ("掉头", [.uTurn]),
       ("超车", [.overtaking])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def leadVehicleScope : LegalModel (List LeadVehicle) :=
  ⟨law43ModelBinding.reading, [.police, .fire, .ambulance, .engineeringRescue]⟩

@[legal_model] def leadVehicleMapping : LegalModel.EnumerationMapping leadVehicleScope :=
  { entries :=
      [("警车", [.police]),
       ("消防车", [.fire]),
       ("救护车", [.ambulance]),
       ("工程救险车", [.engineeringRescue])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def locationScope : LegalModel (List Location) :=
  ⟨law43ModelBinding.reading,
    [.railwayCrossing, .junction, .narrowBridge, .bend, .steepSlope, .tunnel, .crosswalk, .busyUrbanSegment]⟩

@[legal_model] def locationMapping : LegalModel.EnumerationMapping locationScope :=
  { entries :=
      [("铁路道口", [.railwayCrossing]),
       ("交叉路口", [.junction]),
       ("窄桥", [.narrowBridge]),
       ("弯道", [.bend]),
       ("陡坡", [.steepSlope]),
       ("隧道", [.tunnel]),
       ("人行横道", [.crosswalk]),
       ("市区交通流量大的路段", [.busyUrbanSegment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficFollowing
