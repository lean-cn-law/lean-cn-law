import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayIncident
import CnLaw.Semantics.Administrative.RoadTraffic.Lanes
import CnLaw.Kernel.LegalModel.Attributes

/-! Review of Law 42, 43, 68 and Regulations 44–46, 79, 81, 82.
One vehicle per assessment. Time inputs are ordered event instants on the same
clock. The comparison of two readings of the weather rules sets no priority. -/
namespace CnLaw.Semantics.RoadTrafficSpeedReview

open RoadTrafficBorrowing (Fact)
open RoadTrafficSpeed RoadTrafficFollowing RoadTrafficLanes
open RoadTrafficExpressway RoadTrafficExpresswayAccess

@[legal_auxiliary "三值逻辑合取引理"] private theorem both_iff (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

/-- The original terms refer to items. Test the parent paragraphs too. -/
@[legal_auxiliary "验证父款定位路径可解析"] theorem reviewed_parents :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_46 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_81 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_82 [1]).isSome = true := by
  decide

/-- Check actual item paths, including all four prohibitions, not only successful lookup. -/
@[legal_auxiliary "验证速度与高速各分项动态定位路径一致性"] theorem indirect_items :
    ([Prohibition.precedingVehicleManoeuvre, .possibleOncomingMeeting, .precedingEmergencyVehicle,
      .unsafeLocation].map (fun p => p.citation.map (·.path))) =
      [some [1,1], some [1,2], some [1,3], some [1,4]] ∧
    ([RoadLimitRule.regulations45Sign, .regulations45NoCentreLine, .regulations45OneLane].map
      (fun p => p.citation.map (·.path))) = [some [1], some [1,1], some [1,2]] ∧
    ([SpecialItem.facilities, .manoeuvres, .lowVisibilityWeather, .roadSurface,
      .towingDisabledVehicle].map (fun p => p.citation.map (·.path))) =
      [some [1,1], some [1,2], some [1,3], some [1,4], some [1,5]] ∧
    ([VisibilityTier.under200, .under100, .under50].map (fun p => p.citation.map (·.path))) =
      [some [1,1], some [1,2], some [1,3]] ∧
    ([Conduct.reverse, .overtakeOnRamp, .driveOnShoulder, .stopInEmergencyLane .unknown,
      .learnToDrive].map (fun p => p.citation.map (·.path))) =
      [some [1,1], some [1,2], some [1,3], some [1,4], some [1,5]] := by decide

@[legal_auxiliary "验证速度与高速各款动态定位路径一致性"] theorem indirect_paragraphs :
    (RoadTrafficSpeed.Duty.reduceSpeed.citation.map (·.path)) = some [2] ∧
    (RoadTrafficExpresswayIncident.Duty.reportPromptly.citation.map (·.path)) = some [1] ∧
    (LaneRule.mayBorrowFast.citation.map (·.path)) = some [1] ∧
    (LaneRule.mustNotDisrupt.citation.map (·.path)) = some [2] ∧
    (RampDuty.avoidDisruptingExistingTraffic.citation.map (·.path)) = some [1] ∧
    (RampDuty.reduceSpeedBeforeExiting.citation.map (·.path)) = some [2] := by decide

/-- At night, a marking with no sign leaves both qualitative duties active.
Neither is discharged solely by meeting the numeric limit. -/
theorem night_marking (r : RoadFacts) (weather : WeatherFacts) (danger : Fact) (k : Nat)
    (s : r.applicableSign = .absent) (m : r.applicableMarking = .posted k) :
    dutyTrigger r .yes danger weather .keepSafeSpeed = .yes ∧
    dutyTrigger r .yes danger weather .reduceSpeed = .yes ∧
    assessRoadLimit r .regulations45Marking = .appliesKmh k := by
  cases r
  simp_all [dutyTrigger, PostedLimit.absence, assessRoadLimit]
  exact ⟨rfl, rfl⟩

/-- Lane borrowing for overtaking is assessed independently from the bar on passing
at a junction and the ban on disturbing traffic in affected lanes. -/
theorem junction_borrowing (n : Nat) (many : 2 ≤ n) (o : OvertakingFacts)
    (junction : o.location = .junction) (disrupt : Fact) :
    let lane : Driving := ⟨some n, .no, .no, .no, .no, .yes, .yes, .yes⟩
    applies lane .mayBorrowFast = .yes ∧ overtakingProhibited o = .yes ∧
    disruptsInViolation lane disrupt = disrupt := by
  have h : prohibitionTrigger o .unsafeLocation = .yes := by
    simp [prohibitionTrigger, junction]
    rfl
  simp only [overtakingProhibited, h, disruptsInViolation, applies, multipleLanes, many]
  cases prohibitionTrigger o .precedingVehicleManoeuvre <;>
    cases prohibitionTrigger o .possibleOncomingMeeting <;>
    cases prohibitionTrigger o .precedingEmergencyVehicle <;>
    cases disrupt <;> decide

/-- For a completed departure, missing time evidence remains unknown. A documented
omission of speed reduction is represented separately from an unknown instant. -/
@[legal_model] def reducedBeforeExit (reduced : Fact) (reduction exitTime : Option Nat) : Fact :=
  reduced.both (match reduction, exitTime with
    | some a, some b => if a < b then .yes else .no
    | _, _ => .unknown)

@[legal_model] def exitCompliance (rightIndicator usedDecelerationLane reduced : Fact)
    (reduction exitTime : Option Nat) :=
  (rightIndicator.both usedDecelerationLane).both (reducedBeforeExit reduced reduction exitTime)

theorem exit_order (i l r : Fact) (a b : Nat) :
    exitCompliance i l r (some a) (some b) = .yes ↔
    i = .yes ∧ l = .yes ∧ r = .yes ∧ a < b := by
  simp only [exitCompliance, reducedBeforeExit, both_iff, and_assoc]
  split <;> simp_all

/-- Regulations 85 extends section-specific obligations only by reference.
No local exception or different arrangement is assumed here. -/
@[legal_model] def scopedRampDuty (road : Road) (movement : RampMovement) (d : RampDuty) :=
  (regulationsSectionScope road).both (rampDutyTrigger movement d)

theorem ramp_scope (road : Road) :
    scopedRampDuty road .enterFromRamp .leftIndicator = regulationsSectionScope road ∧
    scopedRampDuty road .enterFromRamp .avoidDisruptingExistingTraffic = regulationsSectionScope road ∧
    scopedRampDuty road .exitExpressway .rightIndicator = regulationsSectionScope road ∧
    scopedRampDuty road .exitExpressway .enterDecelerationLane = regulationsSectionScope road ∧
    scopedRampDuty road .exitExpressway .reduceSpeedBeforeExiting =
      conductForbidden road .overtakeInDecelerationLane := by
  cases road <;> decide

theorem exit_controls :
    exitCompliance .yes .yes .yes (some 4) (some 5) = .yes ∧
    exitCompliance .yes .yes .yes (some 5) (some 5) = .no ∧
    exitCompliance .yes .yes .yes (some 6) (some 5) = .no ∧
    exitCompliance .yes .yes .yes none (some 5) = .unknown ∧
    exitCompliance .yes .yes .no none (some 5) = .no ∧
    scopedRampDuty .urbanExpressway .exitExpressway .reduceSpeedBeforeExiting = .yes ∧
    conductForbidden .urbanExpressway .overtakeInDecelerationLane = .yes := by decide

/-- Art. 81(2). Display screens are one channel, not the sole permitted means.
The content test covers the two named reminders. -/
@[legal_model] def guidanceContent (display otherQualifyingMeans speedAdvice gapAdvice : Fact) :=
  (display.either otherQualifyingMeans).both (speedAdvice.both gapAdvice)

theorem guidance_iff (d o s g : Fact) :
    guidanceContent d o s g = .yes ↔ (d = .yes ∨ o = .yes) ∧ s = .yes ∧ g = .yes := by
  simp only [guidanceContent, both_iff]
  have h : d.either o = .yes ↔ d = .yes ∨ o = .yes := by cases d <;> cases o <;> decide
  rw [h]

theorem guidance_due (mm : Nat) :
    managementDutyTrigger (visibilityTier .yes (some mm)) .publishSpeedAndGapGuidance = .yes ↔
      mm < 200000 := by
  by_cases a : mm < 50000 <;> by_cases b : mm < 100000 <;> by_cases c : mm < 200000 <;>
    simp [visibilityTier, a, b, c, managementDutyTrigger] <;> omega

/-- The same unsigned expressway, ordinary small passenger car and fog.
Compare the section-specific tier with cumulative enforcement of Reg. 46(3).
A differing result means tier compliance but failure of the additional cap. -/
@[legal_model] def fogDivergence (mm speed : Nat) : Bool :=
  let ordinary := ordinarySpeedRange .smallPassengerCar .other ⟨none,none⟩
  let scene : DrivingFacts := ⟨.otherMotorVehicle, fun _ => .no, {fog := .yes}, some mm⟩
  let stage := visibilityTier .yes (some mm)
  match effectiveSpeedRange ordinary stage with
  | none => false
  | some r => withinSpeedRange speed r &&
      decide (withinLimit speed (assessSpecialLimit scene .lowVisibilityWeather) = .no)

theorem special_weather_difference (mm speed : Nat) :
    fogDivergence mm speed = true ↔ mm = 50000 ∧ 30000 < speed ∧ speed ≤ 40000 := by
  have active (h : mm ≤ 50000) :
      assessSpecialLimit ⟨.otherMotorVehicle, fun _ => .no, {fog := .yes}, some mm⟩
        .lowVisibilityWeather = .appliesKmh 30 := by
    unfold assessSpecialLimit specialTrigger
    simp only [visibilityAtMost50m, h]
    rfl
  have inactive (h : ¬ mm ≤ 50000) :
      assessSpecialLimit ⟨.otherMotorVehicle, fun _ => .no, {fog := .yes}, some mm⟩
        .lowVisibilityWeather = .triggerAbsent := by
    unfold assessSpecialLimit specialTrigger
    simp only [visibilityAtMost50m, h]
    rfl
  by_cases h : mm ≤ 50000
  · by_cases lt : mm < 50000
    · rw [fogDivergence]
      simp [active h, (visibility_tiers_iff mm).1.mpr lt, effectiveSpeedRange,
        withinSpeedRange, withinLimit, VisibilityTier.maxKmh, ordinarySpeedRange, Vehicle.maxKmh]
      omega
    · have tier := (visibility_tiers_iff mm).2.1.mpr ⟨by omega, by omega⟩
      simp [fogDivergence, active h, tier, effectiveSpeedRange,
        withinSpeedRange, withinLimit, VisibilityTier.maxKmh, ordinarySpeedRange, Vehicle.maxKmh]
      omega
  · simp only [fogDivergence, inactive h]
    split <;> simp [withinLimit] <;> omega

theorem fog_controls :
    fogDivergence 49999 30001 = false ∧ fogDivergence 50000 30000 = false ∧
    fogDivergence 50000 30001 = true ∧ fogDivergence 50000 40000 = true ∧
    fogDivergence 50000 40001 = false ∧ fogDivergence 50001 30001 = false ∧
    guidanceContent .no .yes .yes .yes = .yes ∧ guidanceContent .yes .no .yes .no = .no ∧
    guidanceContent .unknown .no .yes .yes = .unknown := by decide

/-- Art. 68 protects occupants. Art. 82(4) concerns motor vehicle conduct and
requires a separate emergency finding. The road scopes also differ. -/
theorem evacuation_and_stopping (road : Road) (emergency : Fact) :
    let scene : RoadTrafficExpresswayIncident.Facts := ⟨road, .yes, .no, .yes, .yes, .yes⟩
    RoadTrafficExpresswayIncident.dutyTrigger scene
      .moveOccupantsToRightShoulderOrEmergencyLanePromptly = road.expresswayScope ∧
    RoadTrafficExpresswayIncident.dutyTrigger scene .reportPromptly = road.expresswayScope ∧
    conductForbidden road (.stopInEmergencyLane emergency) =
      (regulationsSectionScope road).both emergency.negate := by
  cases road <;> cases emergency <;> decide

/-- Applying Regulations 78, 80 and 81 through 85. The scenario is the same
unsigned small passenger car in a lane with no special minimum, same-lane lead,
known fog, no local changes. This is only the numeric test, not a clearance. -/
@[legal_model] def sectionNumeric (road : Road) (mm speed : Nat) (gapMm : Option Nat) : Fact :=
  let tier := visibilityTier .yes (some mm)
  let base := ordinarySpeedRange .smallPassengerCar .other ⟨none, none⟩
  let speedTest := match effectiveSpeedRange base tier with
    | none => Fact.unknown
    | some r => if withinSpeedRange speed r then Fact.yes else Fact.no
  let gapTest := assessNumericGap gapMm (effectiveFollowingDistance .yes speed tier)
  (regulationsSectionScope road).both (speedTest.both gapTest)

theorem section_reference (mm speed : Nat) (gap : Option Nat) :
    sectionNumeric .urbanExpressway mm speed gap = sectionNumeric .expressway mm speed gap ∧
    sectionNumeric .other mm speed gap = .no := by
  exact ⟨rfl, rfl⟩

theorem urban_gap_switch (gap : Nat) :
    (sectionNumeric .urbanExpressway 99999 40000 (some gap) = .yes ↔ 50000 ≤ gap) ∧
    (sectionNumeric .urbanExpressway 100000 40000 (some gap) = .yes ↔ 100000 ≤ gap) := by
  change ((Fact.yes.both (Fact.yes.both (gapAdequacy (some gap) (some 50000)))) = .yes ↔ _) ∧
    ((Fact.yes.both (Fact.yes.both (gapAdequacy (some gap) (some 100000)))) = .yes ↔ _)
  simp [both_iff, measured_gap_at_or_above_iff]

theorem urban_controls :
    sectionNumeric .urbanExpressway 99999 40000 (some 50000) = .yes ∧
    sectionNumeric .urbanExpressway 100000 40000 (some 50000) = .no ∧
    sectionNumeric .urbanExpressway 100001 40000 (some 100000) = .yes ∧
    sectionNumeric .urbanExpressway 200000 40000 (some 100000) = .no ∧
    sectionNumeric .urbanExpressway 200000 100000 (some 100000) = .unknown ∧
    sectionNumeric .urbanExpressway 99999 40000 none = .unknown ∧
    sectionNumeric .unknown 99999 40000 (some 50000) = .unknown := by decide

@[legal_source] def sourceReg46 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 46, "1"⟩
  quotation := "机动车行驶中遇有下列情形之一的，最高行驶速度不得超过每小时30公里，其中拖拉机、电瓶车、轮式专用机械车不得超过每小时15公里：(一)进出非机动车道，通过铁路道口、急弯路、窄路、窄桥时；(二)掉头、转弯、下陡坡时；(三)遇雾、雨、雪、沙尘、冰雹，能见度在50米以内时；(四)在冰雪、泥泞的道路上行驶时；(五)牵引发生故障的机动车时。"

@[legal_source] def sourceReg79 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 79, "1-2"⟩
  quotation := "机动车从匝道驶入高速公路，应当开启左转向灯，在不妨碍已在高速公路内的机动车正常行驶的情况下驶入车道。机动车驶离高速公路时，应当开启右转向灯，驶入减速车道，降低车速后驶离。"

@[legal_source] def sourceReg81 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 81, "1-2"⟩
  quotation := "机动车在高速公路上行驶，遇有雾、雨、雪、沙尘、冰雹等低能见度气象条件时，应当遵守下列规定：(一)能见度小于200米时，开启雾灯、近光灯、示廓灯和前后位灯，车速不得超过每小时60公里，与同车道前车保持100米以上的距离；(二)能见度小于100米时，开启雾灯、近光灯、示廓灯、前后位灯和危险报警闪光灯，车速不得超过每小时40公里，与同车道前车保持50米以上的距离；(三)能见度小于50米时，开启雾灯、近光灯、示廓灯、前后位灯和危险报警闪光灯，车速不得超过每小时20公里，并从最近的出口尽快驶离高速公路。遇有前款规定情形时，高速公路管理部门应当通过显示屏等方式发布速度限制、保持车距等提示信息。"

@[legal_source] def sourceReg85 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 85, "1-2"⟩
  quotation := "城市快速路的道路交通安全管理，参照本节的规定执行。高速公路、城市快速路的道路交通安全管理工作，省、自治区、直辖市人民政府公安机关交通管理部门可以指定设区的市人民政府公安机关交通管理部门或者相当于同级的公安机关交通管理部门承担。"

@[legal_model] def speedReviewBinding :
    LegalModel ((Fact → Option Nat → Option Nat → Fact) ×
      (Fact → Fact → Fact → Option Nat → Option Nat → Fact) ×
      (Road → RampMovement → RampDuty → Fact) ×
      (Fact → Fact → Fact → Fact → Fact) ×
      (Nat → Nat → Bool) ×
      (Road → Nat → Nat → Option Nat → Fact)) :=
  ⟨{ source := sourceReg81
     supporting :=
       [⟨sourceReg46, .relatedProvision, "能见度50米以内30公里限速与高速40公里限速端点对照"⟩,
        ⟨sourceReg79, .relatedProvision, "驶离高速公路先降速后驶离时序"⟩,
        ⟨sourceReg85, .relatedProvision, "城市快速路参照适用本节限速、车距与匝道规则"⟩]
     methods := [.literal]
     conclusion := "复核高速驶离降速时序、低能见度提示内容、恰好50米能见度下实施条例第46(3)与第81(2)的数值差异以及城市快速路参照适用。"
     scopeNote := "第46(3)与第81(2)在恰好50米处差异仅刻画叠加适用时的数值分歧，不预设优先顺序。"
     externalFacts := ["降速与驶离时点、道路类型、能见度毫米数、实际车速与实测车距。"] },
   (reducedBeforeExit, exitCompliance, scopedRampDuty, guidanceContent, fogDivergence, sectionNumeric)⟩

end CnLaw.Semantics.RoadTrafficSpeedReview
