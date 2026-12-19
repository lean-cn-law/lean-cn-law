import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Law Arts. 61–66 and Regulations Arts. 74–77. Each query concerns
the named role on a road. Rule activation does not establish compliance. -/

namespace CnLaw.Semantics.RoadTrafficPedestrian

open RoadTrafficBorrowing (Fact)

@[legal_model, legal_non_action] inductive WalkingRoute where
  | sidewalk
  | roadside
  deriving DecidableEq, Repr

@[legal_model] def walkingDuty (sidewalkExists : Fact) : WalkingRoute → Fact
  | .sidewalk => sidewalkExists
  | .roadside => sidewalkExists.negate

/-- A pedestrian passing a junction or crossing a road. A crossing
facility is recorded separately from a marked crosswalk as in Art. 75. -/
@[legal_model] structure Crossing where
  junction : Fact
  crossesMotorLane : Fact
  facility : Fact
  crosswalk : Fact
  trafficLight : Fact
  usingCrosswalk : Fact
  approachingVehicle : Fact

@[legal_auxiliary "跨道交法第62条与实施条例第75条的行人过街义务分派标签"] inductive CrossingDuty where
  | useCrosswalkOrFacility
  | followCrosswalkLight
  | confirmSafetyFirst
  | useFacility
  | useCrosswalk
  | observeTraffic
  | proceedStraightAfterSafetyCheck
  | noSuddenAccelerationNearVehicle
  | noBackingOrTurningBackMidway

@[legal_model] def Crossing.fallback (c : Crossing) : Fact :=
  c.crossesMotorLane.both (c.facility.negate.both c.crosswalk.negate)

@[legal_model] def crossingDuty (c : Crossing) : CrossingDuty → Fact
  | .useCrosswalkOrFacility => c.crosswalk.either c.facility
  | .followCrosswalkLight => c.usingCrosswalk.both (c.crosswalk.both c.trafficLight)
  | .confirmSafetyFirst =>
      (c.junction.both (c.trafficLight.negate.both c.crosswalk.negate)).either
        (c.junction.negate.both c.facility.negate)
  | .useFacility => c.crossesMotorLane.both c.facility
  | .useCrosswalk => c.crossesMotorLane.both (c.facility.negate.both c.crosswalk)
  | .observeTraffic | .proceedStraightAfterSafetyCheck | .noBackingOrTurningBackMidway =>
      c.fallback
  | .noSuddenAccelerationNearVehicle => c.fallback.both c.approachingVehicle

theorem facility_excludes_crosswalk_fallback (c : Crossing)
    (h : c.facility = .yes) :
    crossingDuty c .useCrosswalk = .no ∧ c.fallback = .no := by
  cases hm : c.crossesMotorLane <;>
    simp [crossingDuty, Crossing.fallback, h, hm, Fact.both, Fact.negate]

/-- Law Art. 64(1). The inability qualifier applies to both listed groups. -/
@[legal_model] def requiresEscort (preschoolChild mentalIllness intellectualDisability
    cannotRecognize cannotControl : Fact) : Fact :=
  preschoolChild.either ((mentalIllness.either intellectualDisability).both
    (cannotRecognize.either cannotControl))

@[legal_model] def eligibleEscort (guardian delegatedByGuardian dutyOfManagementOrProtection : Fact) : Fact :=
  guardian.either (delegatedByGuardian.either dutyOfManagementOrProtection)

@[legal_model] def missingBlindGuidance (blind cane otherGuidance : Fact) : Fact :=
  blind.both (cane.either otherGuidance).negate

@[legal_model] def vehicleMustYieldToBlind (encountersBlindPedestrian : Fact) : Fact :=
  encountersBlindPedestrian

@[legal_auxiliary "道交法第65条铁路道口通行义务分派标签"] inductive RailDuty where
  | followSignalsOrStaff
  | confirmNoTrainThenCrossPromptly

@[legal_model] def railDuty (signal staffPresent : Fact) : RailDuty → Fact
  | .followSignalsOrStaff => signal.either staffPresent
  | .confirmNoTrainThenCrossPromptly => signal.negate.both staffPresent.negate

theorem rail_fallback_iff (signal staff : Fact) :
    railDuty signal staff .confirmNoTrainThenCrossPromptly = .yes ↔
      signal = .no ∧ staff = .no := by
  cases signal <;> cases staff <;> decide

/-- The actor is a pedestrian for Arts. 63 and 74, a passenger for Art. 66,
and a motor vehicle passenger (including boarding) for Art. 77. -/
@[legal_auxiliary "跨道交法第63/66条与实施条例第74/77条的行人与乘车人禁止行为分派标签"] inductive Conduct where
  | crossBarrier | leanOrSitOnBarrier | clingToVehicle | forciblyStopVehicle
  | otherSafetyObstruction
  | carryDangerousGoods | throwOutside | affectSafeDriving
  | useSkatingDeviceOnRoad
  | sitOrLie | linger | play
  | chaseVehicle | throwAtVehicle | otherSimilarObstruction
  | hailMotorVehicle | boardOrExitOnLeft
  | impedeOthersWithDoor
  | interfereWithDriving | extendBodyOutside | jumpOff
  | rideOtherThanFacingForward

@[legal_model] structure Context where
  onCarriageway : Fact
  inMotorLane : Fact
  motorVehicleMoving : Fact
  twoWheeledMotorcycle : Fact

@[legal_model] def prohibited (c : Context) : Conduct → Fact
  | .sitOrLie | .linger | .play => c.onCarriageway
  | .hailMotorVehicle | .boardOrExitOnLeft => c.inMotorLane
  | .interfereWithDriving | .extendBodyOutside | .jumpOff => c.motorVehicleMoving
  | .rideOtherThanFacingForward => c.twoWheeledMotorcycle
  | _ => .yes

open Generated.RoadTrafficSafetyLaw in
open Generated.RoadTrafficSafetyLawImpl in
@[legal_auxiliary "行人与乘车人禁止行为条文定位辅助函数"] def Conduct.citation (action : Conduct) : Option TextPosition :=
  let atPath := TextPosition.ofPath? Generated.corpusDigest?
  match action with
  | .crossBarrier | .leanOrSitOnBarrier | .clingToVehicle | .forciblyStopVehicle
  | .otherSafetyObstruction => atPath Generated.RoadTrafficSafetyLaw.sec_63 [1]
  | .carryDangerousGoods | .throwOutside | .affectSafeDriving =>
      atPath Generated.RoadTrafficSafetyLaw.sec_66 [1]
  | .useSkatingDeviceOnRoad => atPath Generated.RoadTrafficSafetyLawImpl.sec_74 [1, 1]
  | .sitOrLie | .linger | .play => atPath Generated.RoadTrafficSafetyLawImpl.sec_74 [1, 2]
  | .chaseVehicle | .throwAtVehicle | .otherSimilarObstruction =>
      atPath Generated.RoadTrafficSafetyLawImpl.sec_74 [1, 3]
  | .hailMotorVehicle => atPath Generated.RoadTrafficSafetyLawImpl.sec_77 [1, 1]
  | .boardOrExitOnLeft => atPath Generated.RoadTrafficSafetyLawImpl.sec_77 [1, 2]
  | .impedeOthersWithDoor => atPath Generated.RoadTrafficSafetyLawImpl.sec_77 [1, 3]
  | .interfereWithDriving | .extendBodyOutside | .jumpOff =>
      atPath Generated.RoadTrafficSafetyLawImpl.sec_77 [1, 4]
  | .rideOtherThanFacingForward => atPath Generated.RoadTrafficSafetyLawImpl.sec_77 [1, 5]

@[legal_auxiliary "验证禁止行为条文定位路径可解析"] theorem conduct_citation_resolves (a : Conduct) : a.citation.isSome = true := by
  cases a <;> decide

@[legal_auxiliary "验证行人章节条文定位路径可解析"] theorem pedestrian_citations_resolve :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_61 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_62 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_64 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_64 [2]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_65 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_75 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_76 [1]).isSome = true :=
  by decide

/-- Art. 76, for one row of a pedestrian formation. -/
@[legal_model] def rowTooWide (controlInForce : Fact) (people : Option Nat) : Fact :=
  controlInForce.negate.both <|
    match people with
    | some n => if n > 2 then .yes else .no
    | none => .unknown

theorem row_too_wide_iff (control : Fact) (n : Nat) :
    rowTooWide control (some n) = .yes ↔ control = .no ∧ n > 2 := by
  cases control <;> by_cases h : n > 2 <;> simp [rowTooWide, Fact.both, Fact.negate, h]

example : walkingDuty .yes .sidewalk = .yes ∧ walkingDuty .no .roadside = .yes ∧
    walkingDuty .unknown .roadside = .unknown := by decide

@[legal_auxiliary "有信号灯人行横道示例场景常量"] private def marked : Crossing :=
  ⟨.yes, .yes, .no, .yes, .yes, .yes, .yes⟩

example : crossingDuty marked .followCrosswalkLight = .yes ∧
    crossingDuty marked .useCrosswalk = .yes ∧
    crossingDuty { marked with facility := .yes } .useFacility = .yes ∧
    crossingDuty { marked with facility := .unknown } .useCrosswalk = .unknown ∧
    crossingDuty { marked with junction := .no } .confirmSafetyFirst = .yes := by decide

example : let c := { marked with crosswalk := .no, usingCrosswalk := .no, trafficLight := .no }
    crossingDuty c .confirmSafetyFirst = .yes ∧
    crossingDuty c .observeTraffic = .yes ∧
    crossingDuty c .proceedStraightAfterSafetyCheck = .yes ∧
    crossingDuty c .noSuddenAccelerationNearVehicle = .yes ∧
    crossingDuty { c with approachingVehicle := .no } .noSuddenAccelerationNearVehicle = .no ∧
    crossingDuty { c with approachingVehicle := .no } .noBackingOrTurningBackMidway = .yes := by decide

example : requiresEscort .yes .no .no .no .no = .yes ∧
    requiresEscort .no .no .yes .no .yes = .yes ∧
    requiresEscort .no .yes .no .no .no = .no ∧
    eligibleEscort .no .yes .no = .yes ∧
    missingBlindGuidance .yes .no .yes = .no ∧
    vehicleMustYieldToBlind .yes = .yes ∧
    railDuty .no .unknown .confirmNoTrainThenCrossPromptly = .unknown ∧
    railDuty .no .yes .followSignalsOrStaff = .yes := by decide

example : let c : Context := ⟨.yes, .no, .unknown, .yes⟩
    prohibited c .crossBarrier = .yes ∧ prohibited c .play = .yes ∧
    prohibited c .throwOutside = .yes ∧ prohibited c .boardOrExitOnLeft = .no ∧
    prohibited c .jumpOff = .unknown ∧ prohibited c .rideOtherThanFacingForward = .yes ∧
    prohibited { c with motorVehicleMoving := .no } .extendBodyOutside = .no ∧
    prohibited { c with inMotorLane := .yes } .hailMotorVehicle = .yes := by decide

example : rowTooWide .no (some 1) = .no ∧ rowTooWide .no (some 2) = .no ∧
    rowTooWide .no (some 3) = .yes ∧ rowTooWide .yes (some 3) = .no ∧
    rowTooWide .unknown (some 3) = .unknown ∧ rowTooWide .yes none = .no ∧
    rowTooWide .no none = .unknown := by decide

@[legal_source] def sourceLaw61 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 61, "1"⟩
  quotation := "行人应当在人行道内行走，没有人行道的靠路边行走。"

@[legal_source] def sourceLaw62 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 62, "1"⟩
  quotation := "行人通过路口或者横过道路，应当走人行横道或者过街设施；通过有交通信号灯的人行横道，应当按照交通信号灯指示通行；通过没有交通信号灯、人行横道的路口，或者在没有过街设施的路段横过道路，应当在确认安全后通过。"

@[legal_source] def sourceLaw63 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 63, "1"⟩
  quotation := "行人不得跨越、倚坐道路隔离设施，不得扒车、强行拦车或者实施妨碍道路交通安全的其他行为。"

@[legal_source] def sourceLaw64 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 64, "1-2"⟩
  quotation := "学龄前儿童以及不能辨认或者不能控制自己行为的精神疾病患者、智力障碍者在道路上通行，应当由其监护人、监护人委托的人或者对其负有管理、保护职责的人带领。盲人在道路上通行，应当使用盲杖或者采取其他导盲手段，车辆应当避让盲人。"

@[legal_source] def sourceLaw65 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 65, "1"⟩
  quotation := "行人通过铁路道口时，应当按照交通信号或者管理人员的指挥通行；没有交通信号和管理人员的，应当在确认无火车驶临后，迅速通过。"

@[legal_source] def sourceLaw66 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 66, "1"⟩
  quotation := "乘车人不得携带易燃易爆等危险物品，不得向车外抛洒物品，不得有影响驾驶人安全驾驶的行为。"

@[legal_source] def sourceReg74 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 74, "1"⟩
  quotation := "行人不得有下列行为：(一)在道路上使用滑板、旱冰鞋等滑行工具；(二)在车行道内坐卧、停留、嬉闹；(三)追车、抛物击车等妨碍道路交通安全的行为。"

@[legal_source] def sourceReg75 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 75, "1"⟩
  quotation := "行人横过机动车道，应当从行人过街设施通过；没有行人过街设施的，应当从人行横道通过；没有人行横道的，应当观察来往车辆的情况，确认安全后直行通过，不得在车辆临近时突然加速横穿或者中途倒退、折返。"

@[legal_source] def sourceReg76 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 76, "1"⟩
  quotation := "行人列队在道路上通行，每横列不得超过2人，但在已经实行交通管制的路段不受限制。"

@[legal_source] def sourceReg77 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 77, "1"⟩
  quotation := "乘坐机动车应当遵守下列规定：(一)不得在机动车道上拦乘机动车；(二)在机动车道上不得从机动车左侧上下车；(三)开关车门不得妨碍其他车辆和行人通行；(四)机动车行驶中，不得干扰驾驶，不得将身体任何部分伸出车外，不得跳车；(五)乘坐两轮摩托车应当正向骑坐。"

@[legal_model] def walkingModelBinding : LegalModel (Fact → WalkingRoute → Fact) :=
  ⟨{ source := sourceLaw61
     methods := [.literal]
     conclusion := "道交法第61条规定行人有人行道走人行道、无人行道靠路边行走。"
     scopeNote := "仅评估道路人行道存在事实对行走路径义务的触发。"
     externalFacts := ["道路是否设有人行道。"] },
   walkingDuty⟩

@[legal_model] def walkingRouteScope : LegalModel (List WalkingRoute) :=
  ⟨walkingModelBinding.reading, [.sidewalk, .roadside]⟩

@[legal_model] def walkingRouteMapping : LegalModel.EnumerationMapping walkingRouteScope :=
  { entries :=
      [("人行道", [.sidewalk]),
       ("靠路边", [.roadside])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def crossingAndRailModelBinding :
    LegalModel ((Crossing → Fact) × (Crossing → CrossingDuty → Fact) × (Fact → Fact → RailDuty → Fact)) :=
  ⟨{ source := sourceLaw62
     supporting := [⟨sourceLaw65, .relatedProvision, "行人通过铁路道口通行义务"⟩]
     methods := [.literal]
     conclusion := "道交法第62条、第65条及实施条例第75条规定行人过街层级与铁路道口通行义务。"
     scopeNote := "在实施条例第75条下，行人过街设施优先于人行横道与直行兜底。"
     externalFacts := ["是否路口、是否横过机动车道、过街设施、人行横道、信号灯、临近车辆与铁路信号/管理人员。"] },
   (Crossing.fallback, crossingDuty, railDuty)⟩

@[legal_model] def escortAndBlindModelBinding :
    LegalModel ((Fact → Fact → Fact → Fact → Fact → Fact) × (Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact) × (Fact → Fact)) :=
  ⟨{ source := sourceLaw64
     methods := [.literal]
     conclusion := "道交法第64条规定特殊人群带领义务、适格带领人、盲人导盲要求及车辆避让盲人义务。"
     scopeNote := "不能辨认或不能控制自己行为的限定同时适用于精神疾病患者与智力障碍者。"
     externalFacts := ["行人年龄、疾病或障碍状态、行为能力、带领人身份、导盲手段及车辆遇盲人事实。"] },
   (requiresEscort, eligibleEscort, missingBlindGuidance, vehicleMustYieldToBlind)⟩

@[legal_model] def conductAndFormationModelBinding :
    LegalModel ((Context → Conduct → Fact) × (Fact → Option Nat → Fact)) :=
  ⟨{ source := sourceReg76
     supporting :=
       [⟨sourceReg74, .relatedProvision, "行人道路禁止行为清单"⟩,
        ⟨sourceReg75, .relatedProvision, "行人横过机动车道设施优先层级"⟩,
        ⟨sourceReg77, .relatedProvision, "乘坐机动车五项行为规范"⟩]
     methods := [.literal]
     conclusion := "实施条例第74、76、77条及道交法第63、66条规定行人与乘车人禁止行为及行人列队每横列不超过2人规则。"
     scopeNote := "每项禁止行为按对应角色与场景前提独立判定；交通管制豁免列队宽度限制。"
     externalFacts := ["是否车行道、是否机动车道、车辆是否行驶中、是否两轮摩托车、是否交通管制及每横列人数。"] },
   (prohibited, rowTooWide)⟩

@[legal_model] def lawConductSupportingBinding : LegalModel (Context → Conduct → Fact) :=
  ⟨{ source := sourceLaw63
     supporting := [⟨sourceLaw66, .relatedProvision, "乘车人三类禁止安全妨碍行为"⟩]
     methods := [.literal]
     conclusion := "道交法第63条与第66条规定行人及乘车人的绝对禁止安全妨碍行为。"
     scopeNote := "无场景前提的绝对禁止行为直接返回已触发。"
     externalFacts := ["主体角色与具体禁止行为类别。"] },
   prohibited⟩

end CnLaw.Semantics.RoadTrafficPedestrian
