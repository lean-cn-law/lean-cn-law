import CnLaw.Semantics.Administrative.RoadTraffic.Pedestrian
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 61–66, Regulations 74–77. Roles and the same road event are
stipulated as in RoadTrafficPedestrian. Each result isolates one ground. -/
namespace CnLaw.Semantics.RoadTrafficWalkingAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficPedestrian

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothY (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem eitherY (x y : Fact) :
    x.either y = .yes ↔ x = .yes ∨ y = .yes := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值逻辑否定引理"] private theorem negY (x : Fact) :
    x.negate = .yes ↔ x = .no := by
  cases x <;> decide

theorem sidewalk_cases (s : Fact) :
    (walkingDuty s .sidewalk = .yes ↔ s = .yes) ∧
    (walkingDuty s .roadside = .yes ↔ s = .no) ∧
    (s = .unknown → walkingDuty s .sidewalk = .unknown ∧
      walkingDuty s .roadside = .unknown) := by cases s <;> decide

/-- Law 62. Junction without both aids means neither light nor crosswalk.
The segment branch is outside the junction. The lamp in the second clause
governs the particular crosswalk. -/
theorem crossing_cases (c : Crossing) :
    (crossingDuty c .useCrosswalkOrFacility = .yes ↔
      c.crosswalk = .yes ∨ c.facility = .yes) ∧
    (crossingDuty c .followCrosswalkLight = .yes ↔
      c.usingCrosswalk = .yes ∧ c.crosswalk = .yes ∧ c.trafficLight = .yes) ∧
    (crossingDuty c .confirmSafetyFirst = .yes ↔
      (c.junction = .yes ∧ c.trafficLight = .no ∧ c.crosswalk = .no) ∨
      (c.junction = .no ∧ c.facility = .no)) := by
  simp only [crossingDuty, bothY, eitherY, negY, and_self]

/-- Regulation 75. The vehicle-approach qualifier applies to sudden
acceleration. Reversal on the way is tested separately. -/
theorem motor_crossing_cases (c : Crossing) :
    (crossingDuty c .useFacility = .yes ↔ c.crossesMotorLane = .yes ∧ c.facility = .yes) ∧
    (crossingDuty c .useCrosswalk = .yes ↔
      c.crossesMotorLane = .yes ∧ c.facility = .no ∧ c.crosswalk = .yes) ∧
    (c.fallback = .yes ↔ c.crossesMotorLane = .yes ∧ c.facility = .no ∧ c.crosswalk = .no) ∧
    crossingDuty c .observeTraffic = c.fallback ∧
    crossingDuty c .proceedStraightAfterSafetyCheck = c.fallback ∧
    crossingDuty c .noBackingOrTurningBackMidway = c.fallback ∧
    (crossingDuty c .noSuddenAccelerationNearVehicle = .yes ↔
      c.fallback = .yes ∧ c.approachingVehicle = .yes) := by
  simp only [crossingDuty, Crossing.fallback, bothY, negY, and_self]

/-- A motor-lane crossing. Positive route satisfaction, not total compliance.
When neither route exists, both fields are negative and fallback duties
are assessed separately. -/
@[legal_model] def crossingChoice (facility crosswalk tookFacility tookCrosswalk : Fact) : Fact × Fact :=
  let c : Crossing := ⟨.unknown,.yes,facility,crosswalk,.unknown,tookCrosswalk,.unknown⟩
  (((facility.both tookFacility).either (crosswalk.both tookCrosswalk)),
   ((crossingDuty c .useFacility).both tookFacility).either
     ((crossingDuty c .useCrosswalk).both tookCrosswalk))

theorem choice_difference (f w a b : Fact) :
    crossingChoice f w a b = (.yes,.no) ↔
      f = .yes ∧ w = .yes ∧ a = .no ∧ b = .yes := by
  cases f <;> cases w <;> cases a <;> cases b <;> decide

theorem choice_inclusion (f w a b : Fact) :
    (crossingChoice f w a b).2 = .yes → (crossingChoice f w a b).1 = .yes := by
  cases f <;> cases w <;> cases a <;> cases b <;> decide

theorem crossing_controls :
    let c : Crossing := ⟨.no,.yes,.no,.yes,.yes,.yes,.no⟩
    crossingDuty c .followCrosswalkLight = .yes ∧
    crossingDuty c .confirmSafetyFirst = .yes ∧
    crossingDuty {c with junction := .yes} .confirmSafetyFirst = .no ∧
    crossingDuty {c with junction := .yes, trafficLight := .unknown, crosswalk := .no, usingCrosswalk := .no} .confirmSafetyFirst = .unknown ∧
    crossingChoice .yes .yes .yes .no = (.yes,.yes) ∧
    crossingChoice .unknown .yes .no .yes = (.yes,.unknown) ∧
    crossingDuty {c with crosswalk := .no, usingCrosswalk := .no, trafficLight := .no}
      .noSuddenAccelerationNearVehicle = .no ∧
    crossingDuty {c with crosswalk := .no, usingCrosswalk := .no, trafficLight := .no}
      .noBackingOrTurningBackMidway = .yes := by decide

/-- Law 64. The capacity qualifier is shared by the two listed groups.
Escort status alone does not show that a qualified person is leading. -/
@[legal_model] def escortProvided (leading guardian delegated responsible : Fact) :=
  leading.both (eligibleEscort guardian delegated responsible)

theorem escort_cases (child mental intellectual recognizeImpaired controlImpaired : Fact) :
    requiresEscort child mental intellectual recognizeImpaired controlImpaired = .yes ↔
      child = .yes ∨ ((mental = .yes ∨ intellectual = .yes) ∧
      (recognizeImpaired = .yes ∨ controlImpaired = .yes)) := by
  simp only [requiresEscort, bothY, eitherY]

theorem escort_provision (l g d r : Fact) :
    escortProvided l g d r = .yes ↔ l = .yes ∧ (g = .yes ∨ d = .yes ∨ r = .yes) := by
  simp only [escortProvided, eligibleEscort, bothY, eitherY]

theorem guidance_cases (blind cane other : Fact) :
    (missingBlindGuidance blind cane other = .yes ↔
      blind = .yes ∧ cane = .no ∧ other = .no) ∧
    vehicleMustYieldToBlind blind = blind := by
  cases blind <;> cases cane <;> cases other <;> decide

/-- Law 65. For a crossing already undertaken, the assessment of promptness
is external. Confirmation concerns absence of an approaching train. -/
@[legal_model] def railFallbackSatisfied (signal staff confirmedBefore prompt : Fact) :=
  (railDuty signal staff .confirmNoTrainThenCrossPromptly).both (confirmedBefore.both prompt)

theorem rail_cases (s t c p : Fact) :
    (railDuty s t .followSignalsOrStaff = .yes ↔ s = .yes ∨ t = .yes) ∧
    (railFallbackSatisfied s t c p = .yes ↔ (s = .no ∧ t = .no) ∧ c = .yes ∧ p = .yes) := by
  simp only [railFallbackSatisfied, bothY, railDuty, eitherY, negY, and_self]

theorem vulnerable_controls :
    requiresEscort .yes .unknown .unknown .unknown .unknown = .yes ∧
    requiresEscort .no .yes .no .no .unknown = .unknown ∧
    escortProvided .no .yes .no .no = .no ∧ escortProvided .yes .no .yes .no = .yes ∧
    missingBlindGuidance .yes .no .unknown = .unknown ∧
    vehicleMustYieldToBlind .yes = .yes ∧
    railFallbackSatisfied .no .no .yes .yes = .yes ∧
    railFallbackSatisfied .no .no .no .yes = .no ∧
    railFallbackSatisfied .no .no .yes .unknown = .unknown := by decide

/-- Law 63 and 66 and Regulations 74 and 77. Evaluate the named act
for the eligible actor only. Actual occurrence is distinct from a ban.
The caller classifies dangerous goods, safety effects and obstruction. -/
@[legal_model] def conductBreach (eligible occurred : Fact) (c : Context) (a : Conduct) :=
  (eligible.both occurred).both (prohibited c a)

theorem conduct_cases (role event : Fact) (c : Context) (a : Conduct) :
    conductBreach role event c a = .yes ↔ (role = .yes ∧ event = .yes) ∧
      match a with
      | .crossBarrier | .leanOrSitOnBarrier | .clingToVehicle | .forciblyStopVehicle
      | .otherSafetyObstruction => True
      | .carryDangerousGoods | .throwOutside | .affectSafeDriving => True
      | .useSkatingDeviceOnRoad | .chaseVehicle | .throwAtVehicle
      | .otherSimilarObstruction => True
      | .sitOrLie | .linger | .play => c.onCarriageway = .yes
      | .hailMotorVehicle | .boardOrExitOnLeft => c.inMotorLane = .yes
      | .impedeOthersWithDoor => True
      | .interfereWithDriving | .extendBodyOutside | .jumpOff => c.motorVehicleMoving = .yes
      | .rideOtherThanFacingForward => c.twoWheeledMotorcycle = .yes := by
  cases a <;> simp [conductBreach, bothY, prohibited]

theorem passenger_conduct_iff (role goods throwing interference : Fact) (c : Context) :
    (conductBreach role goods c .carryDangerousGoods = .yes ↔ role = .yes ∧ goods = .yes) ∧
    (conductBreach role throwing c .throwOutside = .yes ↔ role = .yes ∧ throwing = .yes) ∧
    (conductBreach role interference c .affectSafeDriving = .yes ↔
      role = .yes ∧ interference = .yes) := by
  simp [conduct_cases]

theorem conduct_controls :
    let c : Context := ⟨.no,.no,.no,.unknown⟩
    conductBreach .yes .yes c .forciblyStopVehicle = .yes ∧
    conductBreach .yes .unknown c .otherSafetyObstruction = .unknown ∧
    conductBreach .yes .yes c .carryDangerousGoods = .yes ∧
    conductBreach .no .yes c .throwOutside = .no ∧
    conductBreach .yes .yes c .useSkatingDeviceOnRoad = .yes ∧
    conductBreach .yes .yes c .play = .no ∧
    conductBreach .yes .yes c .impedeOthersWithDoor = .yes ∧
    conductBreach .yes .yes c .jumpOff = .no ∧
    conductBreach .yes .yes c .rideOtherThanFacingForward = .unknown := by decide

/-- Regulation 76. One known pedestrian formation on a road, one row. -/
theorem formation_cases (n : Nat) :
    (rowTooWide .no (some n) = .yes ↔ 2 < n) ∧
    rowTooWide .yes (some n) = .no ∧
    rowTooWide .unknown (some n) = (if 2 < n then .unknown else .no) := by
  by_cases h : n > 2 <;> simp [rowTooWide, h, Fact.negate, Fact.both]

theorem formation_controls :
    rowTooWide .no (some 1) = .no ∧ rowTooWide .no (some 2) = .no ∧
    rowTooWide .no (some 3) = .yes ∧ rowTooWide .yes (some 3) = .no ∧
    rowTooWide .no none = .unknown ∧ rowTooWide .yes none = .no := by decide

@[legal_source] def sourceLaw62 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 62, "1"⟩
  quotation := "行人通过路口或者横过道路，应当走人行横道或者过街设施；通过有交通信号灯的人行横道，应当按照交通信号灯指示通行；通过没有交通信号灯、人行横道的路口，或者在没有过街设施的路段横过道路，应当在确认安全后通过。"

@[legal_source] def sourceLaw64 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 64, "0"⟩
  quotation := "学龄前儿童以及不能辨认或者不能控制自己行为的精神疾病患者、智力障碍者在道路上通行，应当由其监护人、监护人委托的人或者对其负有管理、保护职责的人带领。\n盲人在道路上通行，应当使用盲杖或者采取其他导盲手段，车辆应当避让盲人。"

@[legal_source] def sourceLaw65 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 65, "1"⟩
  quotation := "行人通过铁路道口时，应当按照交通信号或者管理人员的指挥通行；没有交通信号和管理人员的，应当在确认无火车驶临后，迅速通过。"

@[legal_source] def sourceReg75 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 75, "1"⟩
  quotation := "行人横过机动车道，应当从行人过街设施通过；没有行人过街设施的，应当从人行横道通过；没有人行横道的，应当观察来往车辆的情况，确认安全后直行通过，不得在车辆临近时突然加速横穿或者中途倒退、折返。"

@[legal_source] def sourceReg74 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 74, "1"⟩
  quotation := "行人不得有下列行为：(一)在道路上使用滑板、旱冰鞋等滑行工具；(二)在车行道内坐卧、停留、嬉闹；(三)追车、抛物击车等妨碍道路交通安全的行为。"

@[legal_model] def crossingChoiceBinding : LegalModel (Fact → Fact → Fact → Fact → Fact × Fact) :=
  ⟨{ source := sourceReg75
     methods := [.literal]
     conclusion := "对照道交法第62条与实施条例第75条，验证过街设施与人行横道并存时选择人行横道在两条款下的精确差异。"
     scopeNote := "仅比较路径满足条件，不替代总合规判定。"
     externalFacts := ["行人过街设施与人行横道存在状态及行人实际通行路径。"] },
   crossingChoice⟩

@[legal_model] def walkingAcceptanceLawBinding :
    LegalModel ((Fact → Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw64
     supporting :=
       [⟨sourceLaw62, .relatedProvision, "行人过街路径与确认安全条件"⟩,
        ⟨sourceLaw65, .relatedProvision, "铁路道口无信号无管理人员兜底迅速通过"⟩]
     methods := [.literal]
     conclusion := "复核特殊人群适格带领人到位判定及铁路道口兜底通行满足条件。"
     scopeNote := "实际带领与带领人资格分别独立核验。"
     externalFacts := ["是否实际带领、带领人身份、铁路信号/管理人员及确认无火车与迅速通过事实。"] },
   (escortProvided, railFallbackSatisfied)⟩

@[legal_model] def conductBreachBinding : LegalModel (Fact → Fact → Context → Conduct → Fact) :=
  ⟨{ source := sourceReg74
     methods := [.literal]
     conclusion := "在主体适格且行为实际发生的前提下核验行人与乘车人禁止行为违背。"
     scopeNote := "危险物品、影响安全驾驶及妨碍通行等定性前提由外部事实输入。"
     externalFacts := ["主体适格、行为发生事实及对应道路/车辆场景上下文。"] },
   conductBreach⟩

end CnLaw.Semantics.RoadTrafficWalkingAcceptance
