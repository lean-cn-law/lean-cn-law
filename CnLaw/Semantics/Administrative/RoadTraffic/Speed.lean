import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Speed rules for a motor vehicle travelling on a road. Numeric limits
are assessed individually. Road types with special regimes are outside the
default limits modeled here. -/

namespace CnLaw.Semantics.RoadTrafficSpeed

open RoadTrafficBorrowing (Fact)

@[legal_auxiliary "限速标志标线标明速度输入类型"] inductive PostedLimit where
  | absent
  | posted (kmh : Nat)
  | presentValueUnknown
  | unknown
  deriving DecidableEq, Repr

@[legal_model] def PostedLimit.absence : PostedLimit → Fact
  | .absent => .yes
  | .posted _ | .presentValueUnknown => .no
  | .unknown => .unknown

@[legal_model, legal_non_action] inductive RoadClass where
  | urbanRoad
  | ordinaryHighway
  | outsideDefaultScope
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "特殊限速体制道路用于排除实施条例第45条默认限速"] RoadClass.outsideDefaultScope
attribute [legal_auxiliary "道路类别未知时的三值认识边界"] RoadClass.unknown

@[legal_model] structure RoadFacts where
  roadClass : RoadClass
  applicableSign : PostedLimit
  applicableMarking : PostedLimit
  noCentreLine : Fact
  oneMotorLaneInDirection : Fact

@[legal_model] structure WeatherFacts where
  fog : Fact := .unknown
  rain : Fact := .unknown
  snow : Fact := .unknown
  dustOrSand : Fact := .unknown
  hail : Fact := .unknown
  icingWeather : Fact := .unknown
  otherAdverseWeather : Fact := .unknown

@[legal_auxiliary "三值事实列表析取折叠辅助函数"] private def anyFact (facts : List Fact) : Fact :=
  facts.foldr Fact.either .no

@[legal_model] private def WeatherFacts.article46Weather (w : WeatherFacts) : Fact :=
  anyFact [w.fog, w.rain, w.snow, w.dustOrSand, w.hail]

@[legal_auxiliary "道交法第42条定性限速义务分派标签"] inductive Duty where
  | keepSafeSpeed
  | reduceSpeed
  deriving DecidableEq, Repr

@[legal_auxiliary "道交法第42条条文定位辅助函数"] def Duty.citation (d : Duty) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_42
    (match d with | .keepSafeSpeed => [1] | .reduceSpeed => [2])

/-- Art. 42 uses signs for the safe-speed clause. Art. 45's marking rule
and other numeric ceilings are assessed independently. -/
@[legal_model] def dutyTrigger (r : RoadFacts) (night dangerousRoad : Fact) (weather : WeatherFacts) :
    Duty → Fact
  | .keepSafeSpeed => r.applicableSign.absence
  | .reduceSpeed => anyFact
      [night, dangerousRoad, weather.article46Weather, weather.icingWeather, weather.otherAdverseWeather]

@[legal_auxiliary "实施条例第46条五项特殊限速情形分派标签"] inductive SpecialItem where
  | facilities
  | manoeuvres
  | lowVisibilityWeather
  | roadSurface
  | towingDisabledVehicle
  deriving DecidableEq, Repr

@[legal_auxiliary "实施条例第46条具体路况与操作事件标签"] inductive Event where
  | enteringOrLeavingNonMotorLane
  | usingRailwayCrossing
  | sharpBend
  | narrowRoad
  | narrowBridge
  | uTurn
  | turn
  | descendingSteepSlope
  | roadWithIceOrSnow
  | muddyRoad
  | towingDisabledMotorVehicle
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive VehicleClass where
  | tractor
  | batteryPoweredCart
  | wheeledSpecialMachinery
  | otherMotorVehicle
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非15公里特例的其他机动车用于区分30公里限速"] VehicleClass.otherMotorVehicle
attribute [legal_auxiliary "车辆类别未知时的三值认识边界"] VehicleClass.unknown

@[legal_model] structure DrivingFacts where
  vehicle : VehicleClass
  event : Event → Fact
  weather : WeatherFacts
  visibilityMm : Option Nat

@[legal_model] def visibilityAtMost50m : Option Nat → Fact
  | some mm => if mm ≤ 50000 then .yes else .no
  | none => .unknown

@[legal_model] def specialTrigger (f : DrivingFacts) : SpecialItem → Fact
  | .facilities => anyFact
      [f.event .enteringOrLeavingNonMotorLane, f.event .usingRailwayCrossing,
       f.event .sharpBend, f.event .narrowRoad, f.event .narrowBridge]
  | .manoeuvres => anyFact [f.event .uTurn, f.event .turn, f.event .descendingSteepSlope]
  | .lowVisibilityWeather => f.weather.article46Weather.both (visibilityAtMost50m f.visibilityMm)
  | .roadSurface => (f.event .roadWithIceOrSnow).either (f.event .muddyRoad)
  | .towingDisabledVehicle => f.event .towingDisabledMotorVehicle

@[legal_auxiliary "限速评估结果封装类型"] inductive Limit where
  | appliesKmh (kmh : Nat)
  | oneOfKmh (first second : Nat)
  | triggerAbsent
  | outsideDefaultScope
  | unknownFacts
  deriving DecidableEq, Repr

@[legal_model] private def Limit.when (trigger : Fact) (bound : Limit) : Limit :=
  match trigger with
  | .yes => bound
  | .no => .triggerAbsent
  | .unknown => .unknownFacts

@[legal_model] def assessSpecialLimit (f : DrivingFacts) (i : SpecialItem) : Limit :=
  Limit.when (specialTrigger f i) <|
    match f.vehicle with
    | .tractor | .batteryPoweredCart | .wheeledSpecialMachinery => .appliesKmh 15
    | .otherMotorVehicle => .appliesKmh 30
    | .unknown => .oneOfKmh 15 30

@[legal_auxiliary "道交法第42条与实施条例第45条道路限速规则分派标签"] inductive RoadLimitRule where
  | law42Sign
  | regulations45Sign
  | regulations45Marking
  | regulations45NoCentreLine
  | regulations45OneLane
  deriving DecidableEq, Repr

@[legal_model] private def assessPosted : PostedLimit → Limit
  | .posted kmh => .appliesKmh kmh
  | .absent => .triggerAbsent
  | .presentValueUnknown | .unknown => .unknownFacts

@[legal_model] private def defaultLimit (r : RoadFacts) (condition : Fact) (urban ordinary : Nat) : Limit :=
  match r.roadClass with
  | .outsideDefaultScope => .outsideDefaultScope
  | _ =>
    Limit.when (r.applicableSign.absence.both (r.applicableMarking.absence.both condition)) <|
      match r.roadClass with
      | .urbanRoad => .appliesKmh urban
      | .ordinaryHighway => .appliesKmh ordinary
      | _ => .unknownFacts

@[legal_model] def assessRoadLimit (r : RoadFacts) : RoadLimitRule → Limit
  | .law42Sign | .regulations45Sign => assessPosted r.applicableSign
  | .regulations45Marking => assessPosted r.applicableMarking
  | .regulations45NoCentreLine => defaultLimit r r.noCentreLine 30 40
  | .regulations45OneLane => defaultLimit r r.oneMotorLaneInDirection 50 70

/-- Retain the two established readings when their use in the same scene
requires specifying precedence. Equal values need no priority decision. -/
@[legal_model] def differentLimits (a b : Limit) : Option (Nat × Nat) :=
  match a, b with
  | .appliesKmh x, .appliesKmh y => if x = y then none else some (x, y)
  | _, _ => none

/-- Compliance with an identified ceiling or two possible ceilings. Speed is
in metres per hour, preserving fractional km/h without floating-point rounding. -/
@[legal_model] def withinLimit (speedMetresPerHour : Nat) : Limit → Fact
  | .appliesKmh kmh => if speedMetresPerHour ≤ kmh * 1000 then .yes else .no
  | .oneOfKmh first second =>
    if speedMetresPerHour ≤ min first second * 1000 then .yes
    else if speedMetresPerHour ≤ max first second * 1000 then .unknown else .no
  | .triggerAbsent | .outsideDefaultScope | .unknownFacts => .unknown

@[legal_auxiliary "道路限速规则条文定位辅助函数"] def RoadLimitRule.citation (rule : RoadLimitRule) : Option TextPosition :=
  match rule with
  | .law42Sign => TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_42 [1]
  | _ => TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_45
      (match rule with
       | .regulations45NoCentreLine => [1, 1]
       | .regulations45OneLane => [1, 2]
       | _ => [1])

@[legal_auxiliary "特殊限速情形条文定位辅助函数"] def SpecialItem.citation (item : SpecialItem) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_46
    (match item with
     | .facilities => [1, 1]
     | .manoeuvres => [1, 2]
     | .lowVisibilityWeather => [1, 3]
     | .roadSurface => [1, 4]
     | .towingDisabledVehicle => [1, 5])

@[legal_auxiliary "验证道交法第42条定位路径可解析"] theorem duty_citations_resolve (d : Duty) : d.citation.isSome = true := by
  cases d <;> decide

@[legal_auxiliary "验证道路限速条文定位路径可解析"] theorem road_limit_citations_resolve (r : RoadLimitRule) : r.citation.isSome = true := by
  cases r <;> decide

@[legal_auxiliary "验证特殊限速条文定位路径可解析"] theorem special_item_citations_resolve (i : SpecialItem) : i.citation.isSome = true := by
  cases i <;> decide

theorem at_or_below_ceiling_iff (speed kmh : Nat) :
    withinLimit speed (.appliesKmh kmh) = .yes ↔ speed ≤ kmh * 1000 := by
  simp [withinLimit]

theorem within_two_candidate_ceilings_iff (speed first second : Nat) :
    (withinLimit speed (.oneOfKmh first second) = .yes ↔
      speed ≤ min first second * 1000) ∧
    (withinLimit speed (.oneOfKmh first second) = .no ↔
      max first second * 1000 < speed) ∧
    (withinLimit speed (.oneOfKmh first second) = .unknown ↔
      min first second * 1000 < speed ∧ speed ≤ max first second * 1000) := by
  have ordered : min first second * 1000 ≤ max first second * 1000 :=
    Nat.mul_le_mul_right 1000 (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _))
  by_cases low : speed ≤ min first second * 1000 <;>
    by_cases high : speed ≤ max first second * 1000 <;>
    simp [withinLimit, low, high] <;> omega

theorem visibility_condition_iff (mm : Nat) :
    visibilityAtMost50m (some mm) = .yes ↔ mm ≤ 50000 := by
  simp [visibilityAtMost50m]

theorem marking_disables_default_limits (r : RoadFacts) (kmh : Nat)
    (marked : r.applicableMarking = .posted kmh) :
    ∀ ceiling, assessRoadLimit r .regulations45NoCentreLine ≠ .appliesKmh ceiling ∧
      assessRoadLimit r .regulations45OneLane ≠ .appliesKmh ceiling := by
  intro ceiling
  cases h : r.roadClass <;>
    cases sign : r.applicableSign <;>
    simp [assessRoadLimit, defaultLimit, h, sign, marked, PostedLimit.absence,
      Fact.both, Limit.when]

@[legal_auxiliary "城市无中心线道路示例常量"] private def urban : RoadFacts :=
  ⟨.urbanRoad, .absent, .absent, .yes, .no⟩

example : assessRoadLimit urban .regulations45NoCentreLine = .appliesKmh 30 ∧
    assessRoadLimit { urban with roadClass := .ordinaryHighway }
      .regulations45NoCentreLine = .appliesKmh 40 ∧
    assessRoadLimit { urban with noCentreLine := .no, oneMotorLaneInDirection := .yes }
      .regulations45OneLane = .appliesKmh 50 ∧
    assessRoadLimit
      { roadClass := .ordinaryHighway, applicableSign := .absent, applicableMarking := .absent,
        noCentreLine := .no, oneMotorLaneInDirection := .yes }
      .regulations45OneLane = .appliesKmh 70 := by decide

example : assessRoadLimit { urban with applicableSign := .presentValueUnknown }
    .regulations45NoCentreLine = .triggerAbsent ∧
    assessRoadLimit { urban with applicableMarking := .unknown }
      .regulations45NoCentreLine = .unknownFacts := by decide

example : let r := { urban with oneMotorLaneInDirection := .yes }
    differentLimits (assessRoadLimit r .regulations45NoCentreLine)
      (assessRoadLimit r .regulations45OneLane) = some (30, 50) := by decide

example : let r := { urban with applicableSign := .posted 60, applicableMarking := .posted 40 }
    differentLimits (assessRoadLimit r .regulations45Sign)
      (assessRoadLimit r .regulations45Marking) = some (60, 40) := by decide

@[legal_auxiliary "无恶劣气象示例常量"] private def clearWeather : WeatherFacts :=
  ⟨.no, .no, .no, .no, .no, .no, .no⟩

example : let r := { urban with applicableMarking := .posted 45 }
    dutyTrigger r .no .no clearWeather .keepSafeSpeed = .yes ∧
    assessRoadLimit r .regulations45Marking = .appliesKmh 45 := by decide

example : dutyTrigger { urban with applicableSign := .posted 60 } .yes .no clearWeather .reduceSpeed = .yes ∧
    dutyTrigger urban .no .yes clearWeather .reduceSpeed = .yes ∧
    dutyTrigger urban .no .no { clearWeather with icingWeather := .yes } .reduceSpeed = .yes ∧
    dutyTrigger urban .no .no { clearWeather with otherAdverseWeather := .yes } .reduceSpeed = .yes ∧
    dutyTrigger urban .no .no { clearWeather with rain := .unknown } .reduceSpeed = .unknown := by decide

@[legal_auxiliary "雾天50米能见度示例场景常量"] private def fogScenario : DrivingFacts :=
  ⟨.otherMotorVehicle, fun _ => .no, { clearWeather with fog := .yes }, some 50000⟩

example : assessSpecialLimit { fogScenario with visibilityMm := some 49999 }
      .lowVisibilityWeather = .appliesKmh 30 ∧
    assessSpecialLimit fogScenario .lowVisibilityWeather = .appliesKmh 30 ∧
    assessSpecialLimit { fogScenario with visibilityMm := some 50001 }
      .lowVisibilityWeather = .triggerAbsent ∧
    assessSpecialLimit { fogScenario with visibilityMm := none }
      .lowVisibilityWeather = .unknownFacts ∧
    assessSpecialLimit { fogScenario with weather := { clearWeather with icingWeather := .yes } }
      .lowVisibilityWeather = .triggerAbsent := by decide

example : assessSpecialLimit { fogScenario with vehicle := .tractor }
      .lowVisibilityWeather = .appliesKmh 15 ∧
    assessSpecialLimit { fogScenario with vehicle := .batteryPoweredCart }
      .lowVisibilityWeather = .appliesKmh 15 ∧
    assessSpecialLimit { fogScenario with vehicle := .wheeledSpecialMachinery }
      .lowVisibilityWeather = .appliesKmh 15 ∧
    assessSpecialLimit { fogScenario with vehicle := .unknown }
      .lowVisibilityWeather = .oneOfKmh 15 30 := by decide

example : let ceiling := assessSpecialLimit { fogScenario with vehicle := .unknown } .lowVisibilityWeather
    withinLimit 15000 ceiling = .yes ∧ withinLimit 15001 ceiling = .unknown ∧
    withinLimit 30000 ceiling = .unknown ∧ withinLimit 30001 ceiling = .no := by decide

@[legal_auxiliary "单事件特殊限速示例构造函数"] private def onEvent (event : Event) : DrivingFacts :=
  ⟨.otherMotorVehicle, fun e => if e = event then .yes else .no, clearWeather, none⟩

example : assessSpecialLimit (onEvent .enteringOrLeavingNonMotorLane) .facilities = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .usingRailwayCrossing) .facilities = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .sharpBend) .facilities = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .narrowRoad) .facilities = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .narrowBridge) .facilities = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .uTurn) .manoeuvres = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .turn) .manoeuvres = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .descendingSteepSlope) .manoeuvres = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .roadWithIceOrSnow) .roadSurface = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .muddyRoad) .roadSurface = .appliesKmh 30 ∧
    assessSpecialLimit (onEvent .towingDisabledMotorVehicle) .towingDisabledVehicle =
      .appliesKmh 30 := by decide

example : assessSpecialLimit { fogScenario with weather := { clearWeather with rain := .yes } }
      .lowVisibilityWeather = .appliesKmh 30 ∧
    assessSpecialLimit { fogScenario with weather := { clearWeather with snow := .yes } }
      .lowVisibilityWeather = .appliesKmh 30 ∧
    assessSpecialLimit { fogScenario with weather := { clearWeather with dustOrSand := .yes } }
      .lowVisibilityWeather = .appliesKmh 30 ∧
    assessSpecialLimit { fogScenario with weather := { clearWeather with hail := .yes } }
      .lowVisibilityWeather = .appliesKmh 30 := by decide

example : withinLimit 29999 (.appliesKmh 30) = .yes ∧
    withinLimit 30000 (.appliesKmh 30) = .yes ∧
    withinLimit 30001 (.appliesKmh 30) = .no ∧
    withinLimit 14999 (.appliesKmh 15) = .yes ∧
    withinLimit 15000 (.appliesKmh 15) = .yes ∧
    withinLimit 15001 (.appliesKmh 15) = .no := by decide

example : withinLimit 45000
      (assessRoadLimit { urban with applicableSign := .posted 60 } .law42Sign) = .yes ∧
    withinLimit 45000 (assessSpecialLimit fogScenario .lowVisibilityWeather) = .no := by decide

@[legal_source] def sourceLaw42 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 42, "1-2"⟩
  quotation := "机动车上道路行驶，不得超过限速标志标明的最高时速。在没有限速标志的路段，应当保持安全车速。夜间行驶或者在容易发生危险的路段行驶，以及遇有沙尘、冰雹、雨、雪、雾、结冰等气象条件时，应当降低行驶速度。"

@[legal_source] def sourceReg45 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 45, "1"⟩
  quotation := "机动车在道路上行驶不得超过限速标志、标线标明的速度。在没有限速标志、标线的道路上，机动车不得超过下列最高行驶速度：(一)没有道路中心线的道路，城市道路为每小时30公里，公路为每小时40公里；(二)同方向只有1条机动车道的道路，城市道路为每小时50公里，公路为每小时70公里。"

@[legal_source] def sourceReg46 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 46, "1"⟩
  quotation := "机动车行驶中遇有下列情形之一的，最高行驶速度不得超过每小时30公里，其中拖拉机、电瓶车、轮式专用机械车不得超过每小时15公里：(一)进出非机动车道，通过铁路道口、急弯路、窄路、窄桥时；(二)掉头、转弯、下陡坡时；(三)遇雾、雨、雪、沙尘、冰雹，能见度在50米以内时；(四)在冰雪、泥泞的道路上行驶时；(五)牵引发生故障的机动车时。"

@[legal_model] def law42ModelBinding :
    LegalModel ((PostedLimit → Fact) × (RoadFacts → Fact → Fact → WeatherFacts → Duty → Fact)) :=
  ⟨{ source := sourceLaw42
     methods := [.literal]
     conclusion := "道交法第42条规定不得超过限速标志、无限速标志路段保持安全车速及夜间/危险路段/恶劣气象降速义务。"
     scopeNote := "第42条仅提限速标志，限速标线由实施条例第45条独立评估。"
     externalFacts := ["限速标志存在性、是否夜间、是否危险路段及气象条件。"] },
   (PostedLimit.absence, dutyTrigger)⟩

@[legal_model] def reg45ModelBinding :
    LegalModel ((RoadFacts → RoadLimitRule → Limit) × (Limit → Limit → Option (Nat × Nat)) ×
      (Nat → Limit → Fact)) :=
  ⟨{ source := sourceReg45
     methods := [.literal]
     conclusion := "实施条例第45条规定标志/标线限速及无限速标志标线时城市道路/公路默认最高时速（30/40/50/70 km/h）。"
     scopeNote := "速度以米/小时精确表示，不引入浮点舍入；不同限速同时存在时仅报告差异而不自设优先顺序。"
     externalFacts := ["道路类别、限速标志与标线值、中心线及单车道事实与行驶速度。"] },
   (assessRoadLimit, differentLimits, withinLimit)⟩

@[legal_model] def roadClassScope : LegalModel (List RoadClass) :=
  ⟨reg45ModelBinding.reading, [.urbanRoad, .ordinaryHighway]⟩

@[legal_model] def roadClassMapping : LegalModel.EnumerationMapping roadClassScope :=
  { entries :=
      [("城市道路", [.urbanRoad]),
       ("公路", [.ordinaryHighway])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg46ModelBinding :
    LegalModel ((Option Nat → Fact) × (DrivingFacts → SpecialItem → Fact) ×
      (DrivingFacts → SpecialItem → Limit)) :=
  ⟨{ source := sourceReg46
     methods := [.literal]
     conclusion := "实施条例第46条规定五类特殊情形30 km/h与三类特种车型15 km/h最高限速，含能见度50米以内精确边界。"
     scopeNote := "车型未知时保留15/30双候选上限三值边界。"
     externalFacts := ["车辆类别、五类特殊场景事件、五类低能见度天气及能见度毫米数。"] },
   (visibilityAtMost50m, specialTrigger, assessSpecialLimit)⟩

@[legal_model] def vehicleClassScope : LegalModel (List VehicleClass) :=
  ⟨reg46ModelBinding.reading, [.tractor, .batteryPoweredCart, .wheeledSpecialMachinery]⟩

@[legal_model] def vehicleClassMapping : LegalModel.EnumerationMapping vehicleClassScope :=
  { entries :=
      [("拖拉机", [.tractor]),
       ("电瓶车", [.batteryPoweredCart]),
       ("轮式专用机械车", [.wheeledSpecialMachinery])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficSpeed
