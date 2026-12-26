import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayAccess
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Generated.SkeletonProofs

/-! Law Art. 68. The general breakdown duties referenced in Art. 52 are
assessed with the expressway warning, evacuation and reporting requirements.
Physical movement of a vehicle and ability to drive normally are separate. -/

namespace CnLaw.Semantics.RoadTrafficExpresswayIncident

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpresswayAccess (Road)

@[legal_model] structure Facts where
  road : Road
  breakdown : Fact
  trafficCrash : Fact
  needsStopForRepair : Fact
  difficultToMove : Fact
  unableToDriveNormally : Fact

@[legal_auxiliary "道交法第68条高速公路故障与事故处置义务分派标签"] inductive Duty where
  | turnOnHazardLightsImmediately
  | moveVehicleClearOfTraffic
  | keepHazardLightsOn
  | placeWarningSign
  | moveOccupantsToRightShoulderOrEmergencyLanePromptly
  | reportPromptly
  | useRescueOrClearanceVehicle
  deriving DecidableEq, Repr

@[legal_model] def dutyTrigger (f : Facts) (duty : Duty) : Fact :=
  f.road.expresswayScope.both <|
    match duty with
    | .turnOnHazardLightsImmediately => f.breakdown.both f.needsStopForRepair
    | .moveVehicleClearOfTraffic => f.breakdown.both (f.needsStopForRepair.both f.difficultToMove.negate)
    | .keepHazardLightsOn => f.breakdown.both (f.needsStopForRepair.both f.difficultToMove)
    | .placeWarningSign => f.breakdown.both f.needsStopForRepair
    | .moveOccupantsToRightShoulderOrEmergencyLanePromptly | .reportPromptly => f.breakdown
    | .useRescueOrClearanceVehicle => (f.breakdown.either f.trafficCrash).both f.unableToDriveNormally

@[legal_auxiliary "道交法第68条条文定位辅助函数"] def Duty.citation (duty : Duty) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_68
    (match duty with | .useRescueOrClearanceVehicle => [2] | _ => [1])

/-- The target of Art. 68(1)'s incorporation is Art. 52 itself. -/
@[legal_auxiliary "道交法第68条第1款准用第52条跨条引用解析辅助函数"] def inheritedBreakdownCitation : Option TextPosition := do
  let ref ← Generated.resolvedRefs.find? fun r =>
    r.site.sec.lawId == "road_traffic_safety_law" &&
    r.site.sec.articleId == ArticleId.ordinary 68 && r.site.path == "1" &&
    r.target.sec.lawId == "road_traffic_safety_law" &&
    r.target.sec.articleId == ArticleId.ordinary 52 && r.target.path == "" && r.words == "本法第五十二条"
  guard ref.ok
  TextPosition.ofPath? Generated.corpusDigest? ref.target.sec [1]

/-- Literal reading of “一百五十米以外”. The sign is placed on the side from which traffic approaches. -/
@[legal_model] def warningPositionValid (onApproachSide : Fact) (distanceMm : Option Nat) : Fact :=
  onApproachSide.both <|
    match distanceMm with
    | some mm => if 150000 < mm then .yes else .no
    | none => .unknown

@[legal_model, legal_non_action] inductive EvacuationDestination where
  | rightShoulder
  | emergencyLane
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非右侧路肩或应急车道转移地点"] EvacuationDestination.other
attribute [legal_auxiliary "人员转移地点未知时的三值认识边界"] EvacuationDestination.unknown

@[legal_model] def compliantEvacuation (prompt : Fact) (destination : EvacuationDestination) : Fact :=
  prompt.both <|
    match destination with
    | .rightShoulder | .emergencyLane => .yes
    | .other => .no
    | .unknown => .unknown

@[legal_model, legal_non_action] inductive TowingVehicle where
  | rescue
  | clearance
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非救援车与非清障车的其他拖曳车辆"] TowingVehicle.other
attribute [legal_auxiliary "拖曳牵引车辆类别未知时的三值认识边界"] TowingVehicle.unknown

@[legal_model] def approvedTowingVehicle : TowingVehicle → Fact
  | .rescue | .clearance => .yes
  | .other => .no
  | .unknown => .unknown

@[legal_auxiliary "验证道交法第68条定位路径及第52条引用可解析"] theorem incident_citations_resolve (duty : Duty) :
    duty.citation.isSome = true ∧
    inheritedBreakdownCitation = TextPosition.ofPath? Generated.corpusDigest?
      Generated.RoadTrafficSafetyLaw.sec_52 [1] := by
  cases duty <;> decide +kernel

theorem warning_distance_iff (mm : Nat) :
    warningPositionValid .yes (some mm) = .yes ↔ 150000 < mm := by
  by_cases farther : 150000 < mm <;> simp [warningPositionValid, Fact.both, farther]

theorem towing_trigger_iff (f : Facts) :
    dutyTrigger f .useRescueOrClearanceVehicle = .yes ↔
      f.road = .expressway ∧ (f.breakdown = .yes ∨ f.trafficCrash = .yes) ∧
      f.unableToDriveNormally = .yes := by
  cases h : f.road <;> cases b : f.breakdown <;> cases c : f.trafficCrash <;>
    cases u : f.unableToDriveNormally <;>
    simp [dutyTrigger, Road.expresswayScope, Fact.both, Fact.either, Fact.negate, h, b, c, u]

@[legal_auxiliary "高速公路故障示例场景常量"] private def breakdownScene : Facts :=
  ⟨.expressway, .yes, .no, .yes, .no, .yes⟩

example : dutyTrigger breakdownScene .turnOnHazardLightsImmediately = .yes ∧
    dutyTrigger breakdownScene .moveVehicleClearOfTraffic = .yes ∧
    dutyTrigger breakdownScene .keepHazardLightsOn = .no ∧
    dutyTrigger breakdownScene .placeWarningSign = .yes ∧
    dutyTrigger breakdownScene .moveOccupantsToRightShoulderOrEmergencyLanePromptly = .yes ∧
    dutyTrigger breakdownScene .reportPromptly = .yes ∧
    dutyTrigger breakdownScene .useRescueOrClearanceVehicle = .yes := by decide

example : let immobile := { breakdownScene with difficultToMove := .yes }
    dutyTrigger immobile .moveVehicleClearOfTraffic = .no ∧
    dutyTrigger immobile .keepHazardLightsOn = .yes ∧
    dutyTrigger immobile .placeWarningSign = .yes := by decide

example : warningPositionValid .yes (some 149999) = .no ∧
    warningPositionValid .yes (some 150000) = .no ∧
    warningPositionValid .yes (some 150001) = .yes ∧
    warningPositionValid .no (some 150001) = .no ∧
    warningPositionValid .yes none = .unknown := by decide

example : compliantEvacuation .yes .rightShoulder = .yes ∧
    compliantEvacuation .yes .emergencyLane = .yes ∧
    compliantEvacuation .no .emergencyLane = .no ∧
    compliantEvacuation .yes .other = .no ∧
    compliantEvacuation .unknown .rightShoulder = .unknown := by decide

example : let crash := { breakdownScene with breakdown := .no, trafficCrash := .yes }
    dutyTrigger crash .useRescueOrClearanceVehicle = .yes ∧
    dutyTrigger { crash with unableToDriveNormally := .no } .useRescueOrClearanceVehicle = .no ∧
    dutyTrigger { crash with unableToDriveNormally := .unknown } .useRescueOrClearanceVehicle =
      .unknown ∧
    approvedTowingVehicle .rescue = .yes ∧ approvedTowingVehicle .clearance = .yes ∧
    approvedTowingVehicle .other = .no := by decide

example : RoadTrafficExpresswayAccess.conductForbidden .expressway (.stopInEmergencyLane .yes) = .no ∧
    dutyTrigger breakdownScene .reportPromptly = .yes ∧
    dutyTrigger breakdownScene .useRescueOrClearanceVehicle = .yes := by decide

@[legal_source] def sourceLaw68 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 68, "1-2"⟩
  quotation := "机动车在高速公路上发生故障时，应当依照本法第五十二条的有关规定办理；但是，警告标志应当设置在故障车来车方向一百五十米以外，车上人员应当迅速转移到右侧路肩上或者应急车道内，并且迅速报警。机动车在高速公路上发生故障或者交通事故，无法正常行驶的，应当由救援车、清障车拖曳、牵引。"

@[legal_model] def law68ModelBinding :
    LegalModel ((Facts → Duty → Fact) × (Fact → Option Nat → Fact) ×
      (Fact → EvacuationDestination → Fact) × (TowingVehicle → Fact)) :=
  ⟨{ source := sourceLaw68
     methods := [.literal]
     conclusion := "道交法第68条规定高速公路故障准用第52条、来车方向150米以外设警示标志、人员迅速转移至右侧路肩或应急车道并报警，以及故障/事故无法正常行驶由救援车、清障车拖曳牵引。"
     scopeNote := "车辆难以移动与无法正常行驶作为两个独立事实输入；150米以外按严格大于150000毫米判定。"
     externalFacts := ["道路类型、故障/事故事实、停车排除/难以移动/无法正常行驶事实、警示标志距离、转移地点与拖曳车型。"] },
   (dutyTrigger, warningPositionValid, compliantEvacuation, approvedTowingVehicle)⟩

/-- Article 52 supplies these conditional breakdown duties. Article 68 sets
the expressway warning distance and separately requires prompt reporting. -/
@[legal_model] def inheritedBreakdownScope : LegalModel (List Duty) :=
  ⟨law68ModelBinding.reading,
   [.turnOnHazardLightsImmediately, .moveVehicleClearOfTraffic,
    .keepHazardLightsOn, .placeWarningSign]⟩

@[legal_model] def inheritedBreakdownMapping : LegalModel.EnumerationMapping inheritedBreakdownScope :=
  inheritedBreakdownScope.mapSingle "机动车在高速公路上发生故障时，应当依照本法第五十二条的有关规定办理"

@[legal_model] def evacuationDestinationScope : LegalModel (List EvacuationDestination) :=
  ⟨law68ModelBinding.reading, [.rightShoulder, .emergencyLane]⟩

@[legal_model] def evacuationDestinationMapping :
    LegalModel.EnumerationMapping evacuationDestinationScope :=
  { entries :=
      [("右侧路肩", [.rightShoulder]),
       ("应急车道", [.emergencyLane])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def towingVehicleScope : LegalModel (List TowingVehicle) :=
  ⟨law68ModelBinding.reading, [.rescue, .clearance]⟩

@[legal_model] def towingVehicleMapping : LegalModel.EnumerationMapping towingVehicleScope :=
  { entries :=
      [("救援车", [.rescue]),
       ("清障车", [.clearance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficExpresswayIncident
