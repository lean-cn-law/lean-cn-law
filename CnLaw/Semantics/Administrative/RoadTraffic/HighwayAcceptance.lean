import CnLaw.Semantics.Administrative.RoadTraffic.SpeedReview
import CnLaw.Kernel.LegalModel.Attributes

/-! Highway acceptance. Law 67–69, Regulations 78–85.
The same-lane comparison alone is numeric. It does not establish safe driving. -/
namespace CnLaw.Semantics.RoadTrafficHighwayAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpressway RoadTrafficExpresswayAccess RoadTrafficExpresswayIncident

@[legal_auxiliary "三值逻辑合取引理"] private theorem both (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- Known qualifying weather, same-lane lead. In the cumulative reading
the 100 m floor under 200 m subsumes the second item's 50 m floor.
No numeric distance is added by item three itself. Units mm, m/h, mm. -/
@[legal_model] def gapReadings (mm speed gap : Nat) : Fact × Fact :=
  let tier := visibilityTier .yes (some mm)
  let check := fun t => assessNumericGap (some gap) (effectiveFollowingDistance .yes speed t)
  (check tier, check (if mm < 200000 then .under200 else tier))

theorem reading_difference (mm speed gap : Nat) (low : speed < 100000) :
    (gapReadings mm speed gap).1 ≠ (gapReadings mm speed gap).2 ↔
      mm < 100000 ∧ 50000 ≤ gap ∧ gap < 100000 := by
  have base := (ordinary_gap_boundary speed).1.mpr low
  by_cases a : mm < 50000
  · simp [gapReadings, (visibility_tiers_iff mm).1.mpr a, show mm < 200000 by omega,
      effectiveFollowingDistance, base, assessNumericGap, RoadTrafficFollowing.gapAdequacy]
    split <;> split <;> simp_all <;> omega
  by_cases b : mm < 100000
  · simp [gapReadings, (visibility_tiers_iff mm).2.1.mpr ⟨by omega,b⟩, show mm < 200000 by omega,
      effectiveFollowingDistance, base, assessNumericGap, RoadTrafficFollowing.gapAdequacy]
    split <;> split <;> simp_all <;> omega
  by_cases c : mm < 200000
  · simp [gapReadings, (visibility_tiers_iff mm).2.2.1.mpr ⟨by omega,c⟩, b, c]
  simp [gapReadings, c, b]

/-- At exactly 100 km/h the ordinary rule gives no numeric floor.
Special-weather floors may still be evaluated, even at an unlawful speed. -/
theorem equality_gap (gap : Nat) :
    gapReadings 200000 100000 gap = (.unknown,.unknown) ∧
    gapReadings 49999 100000 gap =
      (.unknown, RoadTrafficFollowing.gapAdequacy (some gap) (some 100000)) ∧
    gapReadings 50000 100000 gap =
      (RoadTrafficFollowing.gapAdequacy (some gap) (some 50000),
       RoadTrafficFollowing.gapAdequacy (some gap) (some 100000)) := by
  exact ⟨rfl,rfl,rfl⟩

theorem gap_controls :
    gapReadings 49999 20000 49999 = (.no,.no) ∧
    gapReadings 49999 20000 50000 = (.yes,.no) ∧
    gapReadings 50000 30000 99999 = (.yes,.no) ∧
    gapReadings 99999 40000 100000 = (.yes,.yes) ∧
    gapReadings 100000 40000 50000 = (.no,.no) ∧
    gapReadings 200000 99999 50000 = (.yes,.yes) ∧
    gapReadings 200000 100001 50000 = (.no,.no) := by decide

theorem weather_unknowns (d : WeatherDuty) (s : Nat) (t : VisibilityTier) :
    weatherDutyTrigger (visibilityTier .yes none) d = .unknown ∧
    managementDutyTrigger (visibilityTier .unknown (some 199999)) .publishSpeedAndGapGuidance = .unknown ∧
    effectiveFollowingDistance .unknown s t = .unknownFacts ∧
    effectiveFollowingDistance .no s t = .noSameLaneLead ∧
    assessNumericGap none (effectiveFollowingDistance .yes s t) = .unknown := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cases effectiveFollowingDistance .yes s t <;> rfl

theorem weather_actions (t : VisibilityTier) :
    let guidance := managementDutyTrigger t .publishSpeedAndGapGuidance
    weatherDutyTrigger t .fogLights = guidance ∧
    weatherDutyTrigger t .lowBeams = guidance ∧
    weatherDutyTrigger t .outlineLights = guidance ∧
    weatherDutyTrigger t .frontAndRearPositionLights = guidance ∧
    (weatherDutyTrigger t .hazardLights = .yes ↔ t = .under100 ∨ t = .under50) ∧
    (weatherDutyTrigger t .leaveAtNearestExitPromptly = .yes ↔ t = .under50) := by
  cases t <;> decide

theorem fast_gap_agreement (mm speed gap : Nat) (fast : 100000 < speed) :
    (gapReadings mm speed gap).1 = (gapReadings mm speed gap).2 := by
  have base := (ordinary_gap_boundary speed).2.2.mpr fast
  by_cases a : mm < 50000
  · simp [gapReadings, (visibility_tiers_iff mm).1.mpr a, show mm < 200000 by omega,
      effectiveFollowingDistance, base]
  by_cases b : mm < 100000
  · simp [gapReadings, (visibility_tiers_iff mm).2.1.mpr ⟨by omega,b⟩, show mm < 200000 by omega,
      effectiveFollowingDistance, base]
  by_cases c : mm < 200000
  · simp [gapReadings, (visibility_tiers_iff mm).2.2.1.mpr ⟨by omega,c⟩, c]
  simp [gapReadings, c]

/-- Distinguish a lane's published bounds from driver compliance.
Two known posted values, each in km/h. Ordering is a consistency test. -/
@[legal_model] def coherentLaneBounds (lo hi : Nat) : Bool :=
  decide (60 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 120)

theorem compatible_lane (v : Vehicle) (l : Lane) (signs : LaneSigns) :
    (∃ s, withinSpeedRange s (ordinarySpeedRange v l signs) = true) ↔
      signs.minKmh.getD l.minKmh ≤ min v.maxKmh (signs.maxKmh.getD 120) := by
  simp only [speed_range_iff, ordinarySpeedRange, Option.getD]
  constructor
  · rintro ⟨s, h, k⟩
    omega
  · intro h
    exact ⟨signs.minKmh.getD l.minKmh * 1000, Nat.le_refl _, Nat.mul_le_mul_right _ h⟩

theorem posted_controls (s : Nat) (t : VisibilityTier) :
    coherentLaneBounds 59 120 = false ∧ coherentLaneBounds 60 120 = true ∧
    coherentLaneBounds 60 121 = false ∧ coherentLaneBounds 110 90 = false ∧
    managementDutyTrigger t .indicateLaneSpeeds = .yes ∧
    withinSpeedRange s (ordinarySpeedRange .otherMotorVehicle .leftmostOfThreeOrMore
      ⟨none,none⟩) = false ∧
    withinSpeedRange 100000 (ordinarySpeedRange .otherMotorVehicle .leftmostOfThreeOrMore
      ⟨some 100,none⟩) = true := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,by decide⟩
  simp [withinSpeedRange, ordinarySpeedRange, Lane.minKmh, Vehicle.maxKmh]
  omega

@[legal_model] def entryCompliance (leftSignal unobstructedMerge : Fact) : Fact :=
  leftSignal.both unobstructedMerge

theorem ramp_entry (i m : Fact) (d : RampDuty) :
    (entryCompliance i m = .yes ↔ i = .yes ∧ m = .yes) ∧
    rampDutyTrigger .unknown d = .unknown ∧
    rampDutyTrigger .other d = .no ∧
    entryCompliance .yes .unknown = .unknown := by
  cases d <;> exact ⟨both i m,rfl,rfl,rfl⟩

theorem entrance_categories (r : Road) :
    entryForbidden r .pedestrian = r.expresswayScope ∧
    entryForbidden r .nonMotorVehicle = r.expresswayScope ∧
    entryForbidden r .tractor = r.expresswayScope ∧
    entryForbidden r .wheeledSpecialMachinery = r.expresswayScope ∧
    entryForbidden r .articulatedBus = r.expresswayScope ∧
    entryForbidden r .fullTrailerVehicle = r.expresswayScope ∧
    entryForbidden r .unknown = entryForbidden r (.otherMotorVehicle none) ∧
    excessivePostedCeiling r none = entryForbidden r .unknown := by
  cases r <;> decide

theorem inspection_exception (stop police lawfulUrgent : Fact) :
    (inspectionForbidden .expressway stop police lawfulUrgent = .yes ↔
      stop = .yes ∧ (police = .no ∨ lawfulUrgent = .no)) ∧
    (inspectionForbidden .expressway .yes police lawfulUrgent = .no ↔
      police = .yes ∧ lawfulUrgent = .yes) ∧
    inspectionForbidden .urbanExpressway stop police lawfulUrgent = .no := by
  cases stop <;> cases police <;> cases lawfulUrgent <;> decide

/-- Preserve the existing stop-for-repair reading. Compare a broader
interpretation under which the special warning rule attaches to every breakdown. -/
@[legal_model] def broadWarning (f : Facts) : Fact := f.road.expresswayScope.both f.breakdown

theorem warning_difference (f : Facts) :
    (broadWarning f = .yes ∧ dutyTrigger f .placeWarningSign = .no) ↔
    f.road = .expressway ∧ f.breakdown = .yes ∧ f.needsStopForRepair = .no := by
  cases h : f.road <;> cases b : f.breakdown <;> cases s : f.needsStopForRepair <;>
    simp [broadWarning, dutyTrigger, h,b,s,Road.expresswayScope,Fact.both]

theorem breakdown_response (f : Facts) :
    let repair := f.road.expresswayScope = .yes ∧ f.breakdown = .yes ∧ f.needsStopForRepair = .yes
    (dutyTrigger f .turnOnHazardLightsImmediately = .yes ↔ repair) ∧
    (dutyTrigger f .moveVehicleClearOfTraffic = .yes ↔ repair ∧ f.difficultToMove = .no) ∧
    (dutyTrigger f .keepHazardLightsOn = .yes ↔ repair ∧ f.difficultToMove = .yes) ∧
    dutyTrigger f .reportPromptly = broadWarning f ∧
    dutyTrigger f .moveOccupantsToRightShoulderOrEmergencyLanePromptly = broadWarning f := by
  have neg (v : Fact) : v.negate = .yes ↔ v = .no := by cases v <;> decide
  simp only [dutyTrigger,both,neg,and_assoc,broadWarning,and_self]

theorem conduct_scope (r : Road) (a : Conduct) :
    (conductForbidden r a = .yes ↔
      regulationsSectionScope r = .yes ∧
      (match a with
       | .driveInEmergencyLane emergency | .stopInEmergencyLane emergency => emergency = .no
       | _ => True)) := by
  have neg (v : Fact) : v.negate = .yes ↔ v = .no := by cases v <;> decide
  cases a <;> simp [conductForbidden,both,neg]

theorem passenger_scope (r : Road) (truck bike : Fact) :
    passengerForbidden r truck bike = .yes ↔
      regulationsSectionScope r = .yes ∧ (truck = .yes ∨ bike = .yes) := by
  rw [passengerForbidden,both]
  cases truck <;> cases bike <;> simp [Fact.either,Fact.both,Fact.negate]

theorem work_zone (r : Road) (passing : Fact) (d : WorkZoneDuty) :
    (workZoneDutyTrigger r passing d = .yes ↔
      regulationsSectionScope r = .yes ∧ passing = .yes) ∧
    workZoneDutyTrigger .urbanExpressway .unknown d = .unknown := by
  exact ⟨both _ _,rfl⟩

theorem designation_power (r : Road) (province city : Fact) :
    (mayDesignateTrafficAuthority r province city = .yes ↔
      (r = .expressway ∨ r = .urbanExpressway) ∧ province = .yes ∧ city = .yes) ∧
    mayDesignateTrafficAuthority .urbanExpressway .yes .unknown = .unknown := by
  cases r <;> cases province <;> cases city <;> decide

/-- Compare retaining the ordinary minimum with the special weather reading.
A lane change cannot by itself cure a cap below every ordinary minimum. -/
theorem retained_minimum (v : Vehicle) (l : Lane) (s : Nat)
    (slow : s ≤ 40000) :
    withinSpeedRange s (ordinarySpeedRange v l ⟨none, none⟩) = false ∧
    effectiveSpeedRange (ordinarySpeedRange v l ⟨none,none⟩) .under100 =
      some ⟨none,40⟩ ∧
    withinSpeedRange s ⟨none,40⟩ = true := by
  have floor : 60 ≤ l.minKmh := by cases l <;> decide
  refine ⟨?_, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    have tooFast : l.minKmh * 1000 ≤ s := ((speed_range_iff _ _).mp yes).1
    omega
  · cases v <;> rfl
  · simp [withinSpeedRange,slow]

theorem responders (p : Fact) (d : EvacuationDestination) (t : TowingVehicle) :
    (compliantEvacuation p d = .yes ↔
      p = .yes ∧ (d = .rightShoulder ∨ d = .emergencyLane)) ∧
    (approvedTowingVehicle t = .yes ↔ t = .rescue ∨ t = .clearance) ∧
    approvedTowingVehicle .unknown = .unknown ∧
    compliantEvacuation .yes .unknown = .unknown := by
  refine ⟨?_,?_,rfl,rfl⟩
  · cases p <;> cases d <;> decide
  · cases t <;> decide

@[legal_source] def sourceLaw68 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 68, "1-2"⟩
  quotation := "机动车在高速公路上发生故障时，应当依照本法第五十二条的有关规定办理；但是，警告标志应当设置在故障车来车方向一百五十米以外，车上人员应当迅速转移到右侧路肩上或者应急车道内，并且迅速报警。机动车在高速公路上发生故障或者交通事故，无法正常行驶的，应当由救援车、清障车拖曳、牵引。"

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

@[legal_model] def highwayRegAcceptanceBinding :
    LegalModel ((Nat → Nat → Nat → Fact × Fact) × (Nat → Nat → Bool) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg81
     supporting :=
       [⟨sourceReg78, .relatedProvision, "车道标明上下限60至120一致性检验"⟩,
        ⟨sourceReg79, .relatedProvision, "匝道驶入左转向灯与不妨碍主线合取验收"⟩,
        ⟨sourceReg80, .relatedProvision, "常规高速跟车距离与低能见度分档叠加对比"⟩]
     methods := [.literal]
     conclusion := "验收高速公路低能见度分档车距与累计车距解释差异、车道标明上下限一致性及匝道驶入合规条件。"
     scopeNote := "仅作数值与条文触发验收，不推出整体安全驾驶结论。"
     externalFacts := ["能见度毫米数、实际车速、实测车距、车道上下限标志值及匝道驶入事实。"] },
   (gapReadings, coherentLaneBounds, entryCompliance)⟩

@[legal_model] def highwayLaw68AcceptanceBinding : LegalModel (Facts → Fact) :=
  ⟨{ source := sourceLaw68
     methods := [.literal]
     conclusion := "对照道交法第68条故障广义警示与须停车排除故障警示两种读法的精确差异输入。"
     scopeNote := "保留原停车排除故障读法，仅显式刻画两读法差异条件。"
     externalFacts := ["道路类型、故障状态及是否需要停车排除故障。"] },
   broadWarning⟩

end CnLaw.Semantics.RoadTrafficHighwayAcceptance
