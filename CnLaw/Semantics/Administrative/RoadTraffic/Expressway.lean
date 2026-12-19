import CnLaw.Semantics.Administrative.RoadTraffic.Following
import CnLaw.Semantics.Administrative.RoadTraffic.Speed
import CnLaw.Kernel.LegalModel.Attributes

/-! Regulations Arts. 78–81. Speeds are measured in metres per hour
and visibility and gaps in millimetres. Limits retain their statutory units. -/

namespace CnLaw.Semantics.RoadTrafficExpressway

open RoadTrafficBorrowing (Fact)

@[legal_model, legal_non_action] inductive Vehicle where
  | smallPassengerCar
  | otherMotorVehicle
  | motorcycle
  deriving DecidableEq, Repr

@[legal_model] def Vehicle.maxKmh : Vehicle → Nat
  | .smallPassengerCar => 120
  | .otherMotorVehicle => 100
  | .motorcycle => 80

/-- Lane classes relevant to the statutory minimum. -/
@[legal_model, legal_non_action] inductive Lane where
  | leftOfTwo
  | leftmostOfThreeOrMore
  | middleOfThreeOrMore
  /-- Confirmed to have no listed lane-specific minimum. -/
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非列举特设最低车速车道适用60公里兜底最低时速"] Lane.other

@[legal_model] def Lane.minKmh : Lane → Nat
  | .leftOfTwo => 100
  | .leftmostOfThreeOrMore => 110
  | .middleOfThreeOrMore => 90
  | .other => 60

/-- Use none only when the assessed bound has no applicable posted value.
Unresolved sign readings are outside this numeric assessment. -/
@[legal_model] structure LaneSigns where
  minKmh : Option Nat
  maxKmh : Option Nat
  deriving DecidableEq, Repr

@[legal_model] structure SpeedRange where
  minKmh : Option Nat
  maxKmh : Nat
  deriving DecidableEq, Repr

/-- A governing sign supersedes the affected lane value under Art. 78(3).
The vehicle-class cap is assessed independently. Use confirmed sign readings. -/
@[legal_model] def ordinarySpeedRange (v : Vehicle) (lane : Lane) (signs : LaneSigns) : SpeedRange :=
  ⟨some (signs.minKmh.getD lane.minKmh), min v.maxKmh (signs.maxKmh.getD 120)⟩

@[legal_model] def withinSpeedRange (speedMetresPerHour : Nat) (r : SpeedRange) : Bool :=
  decide (r.minKmh.getD 0 * 1000 ≤ speedMetresPerHour) &&
    decide (speedMetresPerHour ≤ r.maxKmh * 1000)

@[legal_model, legal_non_action] inductive RampMovement where
  | enterFromRamp
  | exitExpressway
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非匝道驶入或驶离动作用于排除实施条例第79条触发"] RampMovement.other
attribute [legal_auxiliary "匝道进出状态未知时的三值认识边界"] RampMovement.unknown

@[legal_auxiliary "实施条例第79条匝道驶入与驶离义务分派标签"] inductive RampDuty where
  | leftIndicator
  | avoidDisruptingExistingTraffic
  | rightIndicator
  | enterDecelerationLane
  | reduceSpeedBeforeExiting
  deriving DecidableEq, Repr

@[legal_model] def rampDutyTrigger (movement : RampMovement) (duty : RampDuty) : Fact :=
  match movement, duty with
  | .unknown, _ => .unknown
  | .enterFromRamp, .leftIndicator | .enterFromRamp, .avoidDisruptingExistingTraffic => .yes
  | .exitExpressway, .rightIndicator | .exitExpressway, .enterDecelerationLane |
    .exitExpressway, .reduceSpeedBeforeExiting => .yes
  | _, _ => .no

@[legal_auxiliary "实施条例第79条条文定位辅助函数"] def RampDuty.citation (duty : RampDuty) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_79
    (match duty with
     | .leftIndicator | .avoidDisruptingExistingTraffic => [1]
     | _ => [2])

@[legal_auxiliary "高速公路跟车距离评估结果类型"] inductive DistanceRequirement where
  | noSameLaneLead
  | atLeastMetres (metres : Nat)
  | exact100Unspecified
  | unknownFacts
  deriving DecidableEq, Repr

@[legal_model] def ordinaryFollowingDistance (sameLaneLead : Fact) (speedMetresPerHour : Nat) :
    DistanceRequirement :=
  match sameLaneLead with
  | .no => .noSameLaneLead
  | .unknown => .unknownFacts
  | .yes =>
    if speedMetresPerHour < 100000 then .atLeastMetres 50
    else if 100000 < speedMetresPerHour then .atLeastMetres 100
    else .exact100Unspecified

@[legal_model] def assessNumericGap (measuredMm : Option Nat) : DistanceRequirement → Fact
  | .atLeastMetres metres => RoadTrafficFollowing.gapAdequacy measuredMm (some (metres * 1000))
  | _ => .unknown

@[legal_model, legal_non_action] inductive VisibilityTier where
  | ordinary
  | under200
  | under100
  | under50
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "能见度200米及以上正常气象状态"] VisibilityTier.ordinary
attribute [legal_auxiliary "低能见度等级未知时的三值认识边界"] VisibilityTier.unknown

/-- The three cases are evaluated as successive tiers. Art. 81 uses strict
thresholds. The weather input includes other qualifying low-visibility weather. -/
@[legal_model] def visibilityTier (weather : Fact) (visibilityMm : Option Nat) : VisibilityTier :=
  match weather, visibilityMm with
  | .no, _ => .ordinary
  | .yes, some mm =>
    if mm < 50000 then .under50 else if mm < 100000 then .under100
    else if mm < 200000 then .under200 else .ordinary
  | _, some mm => if 200000 ≤ mm then .ordinary else .unknown
  | _, none => .unknown

@[legal_model] def VisibilityTier.maxKmh : VisibilityTier → Option Nat
  | .under200 => some 60
  | .under100 => some 40
  | .under50 => some 20
  | _ => none

/-- Apply the expressway weather rule for the same low-visibility event.
During an applicable weather tier the ordinary lane minimum is suspended. -/
@[legal_model] def effectiveSpeedRange (ordinary : SpeedRange) (tier : VisibilityTier) : Option SpeedRange :=
  match tier with
  | .ordinary => some ordinary
  | .unknown => none
  | _ => some ⟨none, min ordinary.maxKmh (tier.maxKmh.getD ordinary.maxKmh)⟩

/-- Combine independently applicable numeric gap floors. Only the first two
weather tiers provide a special gap. The third separately requires an exit. -/
@[legal_model] def effectiveFollowingDistance (sameLaneLead : Fact) (speedMetresPerHour : Nat)
    (tier : VisibilityTier) : DistanceRequirement :=
  let ordinary := ordinaryFollowingDistance sameLaneLead speedMetresPerHour
  match sameLaneLead, tier with
  | .no, _ => .noSameLaneLead
  | .unknown, _ | _, .unknown => .unknownFacts
  | .yes, .under200 | .yes, .under100 =>
    let weatherGap := if tier == .under200 then 100 else 50
    match ordinary with
    | .atLeastMetres metres => .atLeastMetres (max metres weatherGap)
    | _ => .atLeastMetres weatherGap
  | .yes, _ => ordinary

@[legal_auxiliary "实施条例第81条低能见度灯光与驶离义务分派标签"] inductive WeatherDuty where
  | fogLights
  | lowBeams
  | outlineLights
  | frontAndRearPositionLights
  | hazardLights
  | leaveAtNearestExitPromptly
  deriving DecidableEq, Repr

@[legal_model] def weatherDutyTrigger (tier : VisibilityTier) (duty : WeatherDuty) : Fact :=
  match tier, duty with
  | .unknown, _ => .unknown
  | .ordinary, _ => .no
  | .under50, _ => .yes
  | .under200, .hazardLights | .under200, .leaveAtNearestExitPromptly |
    .under100, .leaveAtNearestExitPromptly => .no
  | _, _ => .yes

@[legal_auxiliary "实施条例第81条能见度分档定位辅助函数"] def VisibilityTier.citation (tier : VisibilityTier) : Option TextPosition :=
  let position := TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_81
  match tier with
  | .under200 => position [1, 1]
  | .under100 => position [1, 2]
  | .under50 => position [1, 3]
  | _ => none

@[legal_auxiliary "实施条例第78/81条高速管理部门提示义务分派标签"] inductive ManagementDuty where
  | indicateLaneSpeeds
  | publishSpeedAndGapGuidance
  deriving DecidableEq, Repr

@[legal_model] def managementDutyTrigger (tier : VisibilityTier) : ManagementDuty → Fact
  | .indicateLaneSpeeds => .yes
  | .publishSpeedAndGapGuidance =>
    match tier with
    | .ordinary => .no
    | .unknown => .unknown
    | _ => .yes

@[legal_auxiliary "高速管理部门提示义务条文定位辅助函数"] def ManagementDuty.citation : ManagementDuty → Option TextPosition
  | .indicateLaneSpeeds =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_78 [1]
  | .publishSpeedAndGapGuidance =>
    TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_81 [2]

@[legal_auxiliary "验证匝道义务定位路径可解析"] theorem ramp_citation_resolves (duty : RampDuty) : duty.citation.isSome = true := by
  cases duty <;> decide

@[legal_auxiliary "验证高速公路第78至81条定位路径可解析"] theorem expressway_citations_resolve :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_78 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_78 [2]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_78 [3]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_80 [1]).isSome = true ∧
    (VisibilityTier.under200.citation).isSome = true ∧
    (VisibilityTier.under100.citation).isSome = true ∧
    (VisibilityTier.under50.citation).isSome = true ∧
    (ManagementDuty.indicateLaneSpeeds.citation).isSome = true ∧
    (ManagementDuty.publishSpeedAndGapGuidance.citation).isSome = true := by decide

theorem speed_range_iff (speed : Nat) (bounds : SpeedRange) :
    withinSpeedRange speed bounds = true ↔
      bounds.minKmh.getD 0 * 1000 ≤ speed ∧ speed ≤ bounds.maxKmh * 1000 := by
  simp [withinSpeedRange]

theorem ordinary_gap_boundary (speed : Nat) :
    (ordinaryFollowingDistance .yes speed = .atLeastMetres 50 ↔ speed < 100000) ∧
    (ordinaryFollowingDistance .yes speed = .exact100Unspecified ↔ speed = 100000) ∧
    (ordinaryFollowingDistance .yes speed = .atLeastMetres 100 ↔ 100000 < speed) := by
  unfold ordinaryFollowingDistance
  by_cases below : speed < 100000 <;> by_cases above : 100000 < speed <;>
    simp [below, above] <;> omega

theorem poor_visibility_retains_high_speed_gap (speed : Nat) (above : 100000 < speed) :
    effectiveFollowingDistance .yes speed .under100 = .atLeastMetres 100 := by
  have base := (ordinary_gap_boundary speed).2.2.mpr above
  simp [effectiveFollowingDistance, base]

theorem visibility_tiers_iff (mm : Nat) :
    (visibilityTier .yes (some mm) = .under50 ↔ mm < 50000) ∧
    (visibilityTier .yes (some mm) = .under100 ↔ 50000 ≤ mm ∧ mm < 100000) ∧
    (visibilityTier .yes (some mm) = .under200 ↔ 100000 ≤ mm ∧ mm < 200000) ∧
    (visibilityTier .yes (some mm) = .ordinary ↔ 200000 ≤ mm) := by
  unfold visibilityTier
  by_cases a : mm < 50000 <;> by_cases b : mm < 100000 <;>
    by_cases c : mm < 200000 <;> simp [a,b,c] <;> omega

@[legal_auxiliary "无额外限速标志示例常量"] private def unsigned : LaneSigns := ⟨none, none⟩

example : ordinarySpeedRange .smallPassengerCar .leftOfTwo unsigned = ⟨some 100, 120⟩ ∧
    ordinarySpeedRange .otherMotorVehicle .middleOfThreeOrMore unsigned = ⟨some 90, 100⟩ ∧
    ordinarySpeedRange .motorcycle .other unsigned = ⟨some 60, 80⟩ ∧
    ordinarySpeedRange .smallPassengerCar .leftmostOfThreeOrMore unsigned = ⟨some 110, 120⟩ ∧
    ordinarySpeedRange .otherMotorVehicle .leftOfTwo ⟨some 70, some 110⟩ = ⟨some 70, 100⟩ := by decide

example : rampDutyTrigger .enterFromRamp .leftIndicator = .yes ∧
    rampDutyTrigger .enterFromRamp .avoidDisruptingExistingTraffic = .yes ∧
    rampDutyTrigger .exitExpressway .rightIndicator = .yes ∧
    rampDutyTrigger .exitExpressway .enterDecelerationLane = .yes ∧
    rampDutyTrigger .exitExpressway .reduceSpeedBeforeExiting = .yes ∧
    rampDutyTrigger .exitExpressway .leftIndicator = .no := by decide

example : ordinaryFollowingDistance .yes 99999 = .atLeastMetres 50 ∧
    ordinaryFollowingDistance .yes 100000 = .exact100Unspecified ∧
    ordinaryFollowingDistance .yes 100001 = .atLeastMetres 100 ∧
    assessNumericGap (some 99999) (.atLeastMetres 100) = .no ∧
    assessNumericGap (some 100000) (.atLeastMetres 100) = .yes ∧
    assessNumericGap (some 49999) (.atLeastMetres 50) = .no ∧
    assessNumericGap (some 50000) (.atLeastMetres 50) = .yes := by decide

example : visibilityTier .yes (some 200000) = .ordinary ∧
    visibilityTier .yes (some 199999) = .under200 ∧
    visibilityTier .yes (some 100000) = .under200 ∧
    visibilityTier .yes (some 99999) = .under100 ∧
    visibilityTier .yes (some 50000) = .under100 ∧
    visibilityTier .yes (some 49999) = .under50 ∧
    visibilityTier .yes none = .unknown := by decide

example : effectiveSpeedRange (ordinarySpeedRange .smallPassengerCar .leftOfTwo unsigned) .under100 =
      some ⟨none, 40⟩ ∧
    effectiveSpeedRange (ordinarySpeedRange .smallPassengerCar .other ⟨none, some 30⟩) .under100 =
      some ⟨none, 30⟩ ∧
    effectiveFollowingDistance .yes 60000 .under200 = .atLeastMetres 100 ∧
    effectiveFollowingDistance .yes 40000 .under100 = .atLeastMetres 50 ∧
    effectiveFollowingDistance .yes 100001 .under100 = .atLeastMetres 100 ∧
    effectiveFollowingDistance .yes 20000 .under50 = .atLeastMetres 50 ∧
    effectiveFollowingDistance .no 20000 .under50 = .noSameLaneLead ∧
    weatherDutyTrigger .under200 .hazardLights = .no ∧
    weatherDutyTrigger .under100 .hazardLights = .yes ∧
    weatherDutyTrigger .under50 .leaveAtNearestExitPromptly = .yes ∧
    managementDutyTrigger .under200 .publishSpeedAndGapGuidance = .yes ∧
    managementDutyTrigger .ordinary .indicateLaneSpeeds = .yes := by decide

/-- The same fog reading falls into different rules on ordinary roads
and expressways. It is the statutory cutoff, not a rounding distinction. -/
example : let fog : RoadTrafficSpeed.DrivingFacts :=
      ⟨.otherMotorVehicle, fun _ => .no, { fog := .yes }, some 50000⟩
    RoadTrafficSpeed.assessSpecialLimit fog .lowVisibilityWeather = .appliesKmh 30 ∧
      (visibilityTier .yes (some 50000)).maxKmh = some 40 := by decide

@[legal_source] def sourceReg78 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 78, "1-3"⟩
  quotation := "高速公路应当标明车道的行驶速度，最高车速不得超过每小时120公里，最低车速不得低于每小时60公里。在高速公路上行驶的小型载客汽车最高车速不得超过每小时120公里，其他机动车不得超过每小时100公里，摩托车不得超过每小时80公里。同方向有2条车道的，左侧车道的最低车速为每小时100公里；同方向有3条以上车道的，最左侧车道的最低车速为每小时110公里，中间车道的最低车速为每小时90公里。道路限速标志标明的车速与上述车道行驶车速的规定不一致的，按照道路限速标志标明的车速行驶。"

@[legal_source] def sourceReg79 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 79, "1-2"⟩
  quotation := "机动车从匝道驶入高速公路，应当开启左转向灯，在不妨碍已在高速公路内的机动车正常行驶的情况下驶入车道。机动车驶离高速公路时，应当开启右转向灯，驶入减速车道，降低车速后驶离。"

@[legal_source] def sourceReg80 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 80, "1"⟩
  quotation := "机动车在高速公路上行驶，车速超过每小时100公里时，应当与同车道前车保持100米以上的距离，车速低于每小时100公里时，与同车道前车距离可以适当缩短，但最小距离不得少于50米。"

@[legal_source] def sourceReg81 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 81, "1-2"⟩
  quotation := "机动车在高速公路上行驶，遇有雾、雨、雪、沙尘、冰雹等低能见度气象条件时，应当遵守下列规定：(一)能见度小于200米时，开启雾灯、近光灯、示廓灯和前后位灯，车速不得超过每小时60公里，与同车道前车保持100米以上的距离；(二)能见度小于100米时，开启雾灯、近光灯、示廓灯、前后位灯和危险报警闪光灯，车速不得超过每小时40公里，与同车道前车保持50米以上的距离；(三)能见度小于50米时，开启雾灯、近光灯、示廓灯、前后位灯和危险报警闪光灯，车速不得超过每小时20公里，并从最近的出口尽快驶离高速公路。遇有前款规定情形时，高速公路管理部门应当通过显示屏等方式发布速度限制、保持车距等提示信息。"

@[legal_model] def reg78ModelBinding :
    LegalModel ((Vehicle → Nat) × (Lane → Nat) × (Vehicle → Lane → LaneSigns → SpeedRange) ×
      (Nat → SpeedRange → Bool)) :=
  ⟨{ source := sourceReg78
     methods := [.literal]
     conclusion := "实施条例第78条规定高速公路车型最高车速（120/100/80）、分车道最低车速（110/100/90/60）及限速标志优先规则。"
     scopeNote := "车道限速标志覆盖车道速度，车型上限独立保留。"
     externalFacts := ["车型类别、车道位置、道路限速标志值及实际车速。"] },
   (Vehicle.maxKmh, Lane.minKmh, ordinarySpeedRange, withinSpeedRange)⟩

@[legal_model] def vehicleScope : LegalModel (List Vehicle) :=
  ⟨reg78ModelBinding.reading, [.smallPassengerCar, .otherMotorVehicle, .motorcycle]⟩

@[legal_model] def vehicleMapping : LegalModel.EnumerationMapping vehicleScope :=
  { entries :=
      [("小型载客汽车", [.smallPassengerCar]),
       ("其他机动车", [.otherMotorVehicle]),
       ("摩托车", [.motorcycle])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def laneScope : LegalModel (List Lane) :=
  ⟨reg78ModelBinding.reading, [.leftOfTwo, .leftmostOfThreeOrMore, .middleOfThreeOrMore]⟩

@[legal_model] def laneMapping : LegalModel.EnumerationMapping laneScope :=
  { entries :=
      [("左侧车道", [.leftOfTwo]),
       ("最左侧车道", [.leftmostOfThreeOrMore]),
       ("中间车道", [.middleOfThreeOrMore])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg79ModelBinding : LegalModel (RampMovement → RampDuty → Fact) :=
  ⟨{ source := sourceReg79
     methods := [.literal]
     conclusion := "实施条例第79条规定从匝道驶入与驶离高速公路的转向灯、不妨碍主线、减速车道与降速义务。"
     scopeNote := "各义务按驶入/驶离动作分别触发。"
     externalFacts := ["车辆处于匝道驶入或驶离状态。"] },
   rampDutyTrigger⟩

@[legal_model] def rampMovementScope : LegalModel (List RampMovement) :=
  ⟨reg79ModelBinding.reading, [.enterFromRamp, .exitExpressway]⟩

@[legal_model] def rampMovementMapping : LegalModel.EnumerationMapping rampMovementScope :=
  { entries :=
      [("从匝道驶入高速公路", [.enterFromRamp]),
       ("驶离高速公路", [.exitExpressway])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg80ModelBinding :
    LegalModel ((Fact → Nat → DistanceRequirement) × (Option Nat → DistanceRequirement → Fact)) :=
  ⟨{ source := sourceReg80
     methods := [.literal]
     conclusion := "实施条例第80条规定高速公路车速超过100 km/h保持100米以上、低于100 km/h不少于50米车距，并显式保留恰好100 km/h未规定端点。"
     scopeNote := "恰好每小时100公里不擅自归入任一分支。"
     externalFacts := ["同车道前车存在性、车速与实测车距毫米数。"] },
   (ordinaryFollowingDistance, assessNumericGap)⟩

@[legal_model] def reg81ModelBinding :
    LegalModel ((Fact → Option Nat → VisibilityTier) × (VisibilityTier → Option Nat) ×
      (SpeedRange → VisibilityTier → Option SpeedRange) ×
      (Fact → Nat → VisibilityTier → DistanceRequirement) ×
      (VisibilityTier → WeatherDuty → Fact) × (VisibilityTier → ManagementDuty → Fact)) :=
  ⟨{ source := sourceReg81
     methods := [.literal]
     conclusion := "实施条例第81条规定200/100/50米三级低能见度限速、车距、灯光与驶离义务及管理部门提示义务。"
     scopeNote := "三档低能见度按严格小于阈值分级；特殊天气下暂停常规车道最低时速。"
     externalFacts := ["低能见度气象存在性、能见度毫米数、同车道前车及实际车速。"] },
   (visibilityTier, VisibilityTier.maxKmh, effectiveSpeedRange, effectiveFollowingDistance,
    weatherDutyTrigger, managementDutyTrigger)⟩

@[legal_model] def visibilityTierScope : LegalModel (List VisibilityTier) :=
  ⟨reg81ModelBinding.reading, [.under200, .under100, .under50]⟩

@[legal_model] def visibilityTierMapping : LegalModel.EnumerationMapping visibilityTierScope :=
  { entries :=
      [("能见度小于200米", [.under200]),
       ("能见度小于100米", [.under100]),
       ("能见度小于50米", [.under50])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficExpressway
