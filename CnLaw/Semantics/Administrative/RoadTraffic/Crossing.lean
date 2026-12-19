import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing

/-! Road Traffic Safety Regulations Art. 70(1), for crossing a motor-vehicle
lane on a road segment. Each textual trigger is assessed independently.
The fallback reads the absence of both designated options, or inconvenience
of a pedestrian crossing facility, as the conditions stated for direct crossing. -/

namespace CnLaw.Semantics.RoadTrafficCrossing

open RoadTrafficBorrowing

@[legal_model, legal_non_action] inductive Vehicle where
  | bicycle
  | electricBicycle
  | tricycle
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非条例70(1)列举车型用于排除条款适用"] Vehicle.other
attribute [legal_auxiliary "车型未知用于三值认识边界"] Vehicle.unknown

@[legal_model] def Vehicle.covered : Vehicle → Fact
  | .bicycle | .electricBicycle | .tricycle => .yes
  | .other => .no
  | .unknown => .unknown

@[legal_model, legal_non_action] inductive PedestrianFacility where
  | absent
  | convenient
  | inconvenient
  | presentUnknownConvenience
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "无行人过街设施情形用于兜底直行分支"] PedestrianFacility.absent
attribute [legal_auxiliary "过街设施存在但便利性未知用于三值认识边界"] PedestrianFacility.presentUnknownConvenience
attribute [legal_auxiliary "过街设施状态未知用于三值认识边界"] PedestrianFacility.unknown

@[legal_model] def PedestrianFacility.exists : PedestrianFacility → Fact
  | .absent => .no
  | .unknown => .unknown
  | _ => .yes

@[legal_model] def PedestrianFacility.inconvenientFact : PedestrianFacility → Fact
  | .inconvenient => .yes
  | .presentUnknownConvenience | .unknown => .unknown
  | _ => .no

@[legal_model] structure CrossingFacts where
  context : RoadContext
  vehicle : Vehicle
  crossesMotorLane : Fact
  markedCrosswalk : Fact
  facility : PedestrianFacility
  safetyConfirmed : Fact

@[legal_model, legal_non_action] inductive Action where
  | dismountAndPush
  | useDesignatedCrossing
  | confirmSafetyBeforeDirectCrossing
  | crossStraightAfterSafetyConfirmed
  deriving DecidableEq, Repr

@[legal_model] def citation : Loc :=
  ⟨Generated.RoadTrafficSafetyLawImpl.sec_70, "1", some 0⟩

@[legal_model] private def fallbackCondition (f : CrossingFacts) : Fact :=
  (f.markedCrosswalk.negate.both f.facility.exists.negate).either f.facility.inconvenientFact

@[legal_model] private def ruleCondition (f : CrossingFacts) : Action → Fact
  | .dismountAndPush => .yes
  | .useDesignatedCrossing => f.markedCrosswalk.either f.facility.exists
  | .confirmSafetyBeforeDirectCrossing => fallbackCondition f
  | .crossStraightAfterSafetyConfirmed => (fallbackCondition f).both f.safetyConfirmed

/-- Report the trigger of the selected obligation or condition independently.
If a designated crossing exists and the fallback wording also applies, the
assessment leaves their legal interaction to a separate interpretation. -/
@[legal_model] def assess (f : CrossingFacts) (a : Action) : Outcome :=
  assessCondition f.context (f.vehicle.covered.both (f.crossesMotorLane.both (ruleCondition f a)))

@[legal_source] def sourceReg70p1 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 70, "1"⟩
  quotation := "驾驶自行车、电动自行车、三轮车在路段上横过机动车道，应当下车推行，有人行横道或者行人过街设施的，应当从人行横道或者行人过街设施通过；没有人行横道、没有行人过街设施或者不便使用行人过街设施的，在确认安全后直行通过。"

@[legal_model] def crossingModelBinding :
    LegalModel ((CrossingFacts → Action → Outcome) × Loc) :=
  ⟨{ source := sourceReg70p1
     methods := [.literal]
     conclusion := "实施条例第70条第1款分别评估三类非机动车在路段横过机动车道时的下车推行义务、走人行横道或过街设施义务、以及无设施或不便使用时的确认安全直行通过条件。"
     scopeNote := "各项条件独立评估；指定过街与不便使用兜底同时触发时的规范互动留作单独解释。"
     externalFacts := ["路段上下文、车型、是否横过机动车道、人行横道与过街设施便利性及是否确认安全。"] },
   (assess, citation)⟩

@[legal_model] def vehicleScope : LegalModel (List Vehicle) :=
  ⟨crossingModelBinding.reading, [.bicycle, .electricBicycle, .tricycle]⟩

@[legal_model] def vehicleMapping : LegalModel.EnumerationMapping vehicleScope :=
  { entries :=
      [("自行车", [.bicycle]),
       ("电动自行车", [.electricBicycle]),
       ("三轮车", [.tricycle])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def facilityScope : LegalModel (List PedestrianFacility) :=
  ⟨crossingModelBinding.reading, [.convenient, .inconvenient]⟩

@[legal_model] def facilityMapping : LegalModel.EnumerationMapping facilityScope :=
  { entries :=
      [("行人过街设施", [.convenient]),
       ("不便使用行人过街设施", [.inconvenient])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def crossingActionScope : LegalModel (List Action) :=
  ⟨crossingModelBinding.reading,
    [.dismountAndPush, .useDesignatedCrossing, .confirmSafetyBeforeDirectCrossing,
     .crossStraightAfterSafetyConfirmed]⟩

@[legal_model] def crossingActionMapping : LegalModel.EnumerationMapping crossingActionScope :=
  { entries :=
      [("下车推行", [.dismountAndPush]),
       ("从人行横道或者行人过街设施通过", [.useDesignatedCrossing]),
       ("确认安全", [.confirmSafetyBeforeDirectCrossing]),
       ("直行通过", [.crossStraightAfterSafetyConfirmed])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_auxiliary "三值逻辑合取为真的纯逻辑辅助引理"]
private theorem both_yes (a b : Fact) : a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem crossing_citation_in_force : citation.inForce = true := by decide

theorem dismount_duty_iff (f : CrossingFacts) :
    assess f .dismountAndPush = .applies ↔
      f.context = .ordinarySegment ∧ f.vehicle.covered = .yes ∧ f.crossesMotorLane = .yes := by
  simp [assess, ruleCondition, assessCondition_applies, both_yes]

theorem direct_crossing_requires_confirmed_safety (f : CrossingFacts)
    (h : assess f .crossStraightAfterSafetyConfirmed = .applies) :
    f.safetyConfirmed = .yes := by
  simp [assess, ruleCondition, assessCondition_applies, both_yes] at h
  exact h.2.2.2.2

@[legal_auxiliary "用于边界示例的基准横过场景常量"]
private def noFacility : CrossingFacts :=
  ⟨.ordinarySegment, .bicycle, .yes, .no, .absent, .yes⟩

example : assess noFacility .dismountAndPush = .applies := by decide
example : assess noFacility .confirmSafetyBeforeDirectCrossing = .applies := by decide
example : assess noFacility .crossStraightAfterSafetyConfirmed = .applies := by decide
example : assess { noFacility with markedCrosswalk := .yes } .useDesignatedCrossing = .applies := by decide
example : assess { noFacility with markedCrosswalk := .yes } .crossStraightAfterSafetyConfirmed =
    .triggerAbsent := by decide
example : assess { noFacility with facility := .convenient } .useDesignatedCrossing = .applies := by decide
example : assess { noFacility with facility := .inconvenient } .confirmSafetyBeforeDirectCrossing =
    .applies := by decide
example : assess { noFacility with facility := .inconvenient } .useDesignatedCrossing =
    .applies := by decide
example : assess { noFacility with facility := .presentUnknownConvenience }
    .crossStraightAfterSafetyConfirmed = .unknownFacts := by decide
example : assess { noFacility with safetyConfirmed := .no } .crossStraightAfterSafetyConfirmed =
    .triggerAbsent := by decide
example : assess { noFacility with safetyConfirmed := .unknown } .crossStraightAfterSafetyConfirmed =
    .unknownFacts := by decide
example : assess { noFacility with crossesMotorLane := .no } .dismountAndPush = .triggerAbsent := by decide
example : assess { noFacility with vehicle := .other } .dismountAndPush = .triggerAbsent := by decide
example : assess { noFacility with context := .outsideTrial } .dismountAndPush = .outOfScope := by decide

end CnLaw.Semantics.RoadTrafficCrossing
