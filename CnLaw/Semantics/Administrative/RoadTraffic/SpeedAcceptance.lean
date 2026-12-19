import CnLaw.Semantics.Administrative.RoadTraffic.MotorReview
import CnLaw.Semantics.Administrative.RoadTraffic.SpeedReview
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 42–43 and Regulations 45–50. Inputs describe the same vehicle
and manoeuvre. Compliance with one duty does not override another ban. -/
namespace CnLaw.Semantics.RoadTrafficSpeedAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficSpeed RoadTrafficFollowing RoadTrafficPassing RoadTrafficMotorReview

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothYes (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem eitherYes (a b : Fact) :
    a.either b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理"] private theorem negYes (a : Fact) :
    a.negate = .yes ↔ a = .no := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑析取为否引理"] private theorem eitherNo (a b : Fact) :
    a.either b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值事实列表析取折叠引理"] private theorem listedYes (l : List Fact) :
    l.foldr Fact.either .no = .yes ↔ Fact.yes ∈ l := by
  induction l with
  | nil => decide
  | cons a l ih => simp only [List.foldr, eitherYes, ih, List.mem_cons, eq_comm (a := a)]

/-- The same posted value is tested by both sources. The reduction duty
operates even when the sign's existence or value cannot be determined. -/
theorem speed_duties (r : RoadFacts) (night danger : Fact) (w : WeatherFacts) :
    assessRoadLimit r .law42Sign = assessRoadLimit r .regulations45Sign ∧
    (dutyTrigger r night danger w .keepSafeSpeed = .yes ↔ r.applicableSign = .absent) ∧
    (dutyTrigger r night danger w .reduceSpeed = .yes ↔
      Fact.yes ∈ [night,danger,w.fog,w.rain,w.snow,w.dustOrSand,w.hail,w.icingWeather,
        w.otherAdverseWeather]) := by
  refine ⟨rfl, ?_, ?_⟩
  · change r.applicableSign.absence = .yes ↔ _
    cases r.applicableSign <;> simp [PostedLimit.absence]
  · change [night,danger,[w.fog,w.rain,w.snow,w.dustOrSand,w.hail].foldr Fact.either .no,
      w.icingWeather,w.otherAdverseWeather].foldr Fact.either .no = .yes ↔ _
    simp [List.foldr, eitherYes, eq_comm (a := Fact.yes), or_assoc]

/-- If both geometric predicates are supplied, neither ceiling silently
overwrites the other. This does not assume such a lane layout is feasible. -/
theorem road_defaults (c l : Fact) :
    let r : RoadFacts := ⟨.urbanRoad,.absent,.absent,c,l⟩
    let h := {r with roadClass := RoadClass.ordinaryHighway}
    (assessRoadLimit r .regulations45NoCentreLine = .appliesKmh 30 ↔ c = .yes) ∧
    (assessRoadLimit r .regulations45OneLane = .appliesKmh 50 ↔ l = .yes) ∧
    (assessRoadLimit h .regulations45NoCentreLine = .appliesKmh 40 ↔ c = .yes) ∧
    (assessRoadLimit h .regulations45OneLane = .appliesKmh 70 ↔ l = .yes) := by
  cases c <;> cases l <;> decide

theorem special_grounds (f : DrivingFacts) :
    (specialTrigger f .facilities = .yes ↔ Fact.yes ∈
      [f.event .enteringOrLeavingNonMotorLane, f.event .usingRailwayCrossing,
       f.event .sharpBend,f.event .narrowRoad,f.event .narrowBridge]) ∧
    (specialTrigger f .manoeuvres = .yes ↔ Fact.yes ∈
      [f.event .uTurn,f.event .turn,f.event .descendingSteepSlope]) ∧
    (specialTrigger f .lowVisibilityWeather = .yes ↔
      Fact.yes ∈ [f.weather.fog,f.weather.rain,f.weather.snow,f.weather.dustOrSand,f.weather.hail] ∧
        visibilityAtMost50m f.visibilityMm = .yes) ∧
    (specialTrigger f .roadSurface = .yes ↔
      f.event .roadWithIceOrSnow = .yes ∨ f.event .muddyRoad = .yes) ∧
    specialTrigger f .towingDisabledVehicle = f.event .towingDisabledMotorVehicle := by
  refine ⟨listedYes _, listedYes _, ?_, eitherYes _ _, rfl⟩
  change ([f.weather.fog,f.weather.rain,f.weather.snow,f.weather.dustOrSand,f.weather.hail].foldr
    Fact.either .no).both _ = .yes ↔ _
  rw [bothYes, listedYes]

theorem class_ceiling (f : DrivingFacts) (i : SpecialItem) (h : specialTrigger f i = .yes) :
    assessSpecialLimit f i = match f.vehicle with
    | .otherMotorVehicle => .appliesKmh 30
    | .unknown => .oneOfKmh 15 30
    | .tractor | .batteryPoweredCart | .wheeledSpecialMachinery => .appliesKmh 15 := by
  unfold assessSpecialLimit
  rw [h]
  cases f.vehicle <;> rfl

theorem uncertain_class (v : Nat) :
    withinLimit v (.oneOfKmh 15 30) = .unknown ↔ 15000 < v ∧ v ≤ 30000 := by
  change (if v ≤ 15000 then Fact.yes else if v ≤ 30000 then Fact.unknown else .no) = _ ↔ _
  split <;> simp_all <;> omega

theorem passing_ban (f : OvertakingFacts) :
    overtakingProhibited f = .yes ↔
      ∃ p, prohibitionTrigger f p = .yes := by
  simp only [overtakingProhibited, eitherYes]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨.precedingVehicleManoeuvre,h⟩
    · exact ⟨.possibleOncomingMeeting,h⟩
    · exact ⟨.precedingEmergencyVehicle,h⟩
    · exact ⟨.unsafeLocation,h⟩
  · rintro ⟨p,h⟩
    cases p <;> simp [h]

theorem lead_response (line received possible : Fact) (n : Option Nat) :
    leadMustSlowAndYieldRight line n received possible = .yes ↔
      (line = .yes ∨ n = some 1) ∧ received = .yes ∧ possible = .yes := by
  cases n with
  | none => simp [leadMustSlowAndYieldRight, bothYes, eitherYes]
  | some k => by_cases h : k = 1 <;> simp [leadMustSlowAndYieldRight, bothYes, eitherYes, h]

/-- The right indicator must follow establishment of the gap. Merely
observing both before return loses this ordering. Times use one clock. -/
@[legal_model] def orderedReturn (gap indicator back : Option Nat) : Fact :=
  match gap, indicator, back with
  | some g, some i, some b => if g < i ∧ i < b then .yes else .no
  | some g, some i, none => if g < i then .unknown else .no
  | none, some i, some b => if i < b then .unknown else .no
  | some g, none, some b => if g < b then .unknown else .no
  | _, _, _ => .unknown

@[legal_model] def passingCheck (f : OvertakingFacts) (left beams horn confirmed onLeft : Fact)
    (gap indicator back : Option Nat) : Fact :=
  (overtakingProhibited f).negate.both ((overtakeSignalOK left beams horn).both
    (confirmed.both (onLeft.both (orderedReturn gap indicator back))))

theorem passing_order (f : OvertakingFacts) (l b h d s : Fact) (g i r : Nat) :
    passingCheck f l b h d s (some g) (some i) (some r) = .yes ↔
      overtakingProhibited f = .no ∧ (l = .yes ∧ (b = .yes ∨ h = .yes)) ∧
      d = .yes ∧ s = .yes ∧ g < i ∧ i < r := by
  simp only [passingCheck, overtakeSignalOK, bothYes, eitherYes, negYes, orderedReturn]
  split <;> simp_all

/-- One obstruction on a narrow slope, no mountain-side preference.
The up/down entry facts refer to the obstructed segment, independently
of whether the descent has reached midway or the ascent has begun. -/
@[legal_model] def slopePair (upBlocked upEntered downEntered midway started : Fact) : Fact × Fact :=
  let blocked := if upBlocked = .yes then upEntered else downEntered
  let clear := if upBlocked = .yes then downEntered else upEntered
  slopeClaims ⟨meetingScope .yes .no .yes,.yes,.yes,.no,blocked,clear,midway,started,.unknown⟩
    upBlocked

theorem slope_pair_iff (side u d m s : Fact) :
    slopePair side u d m s = (.yes,.yes) ↔
      (side = .yes ∧ ((obstacleFirst u d = .yes ∧ uphillFirst m s = .no) ∨
                      (obstacleFirst u d = .no ∧ uphillFirst m s = .yes))) ∨
      (side = .no ∧ ((obstacleFirst d u = .yes ∧ uphillFirst m s = .yes) ∨
                     (obstacleFirst d u = .no ∧ uphillFirst m s = .no))) := by
  cases side with
  | yes =>
    simp only [reduceCtorEq, true_and, false_and, or_false]
    exact slope_overlap_iff u d m s
  | no =>
    simp only [reduceCtorEq, true_and, false_and, false_or]
    exact descending_overlap_iff d u m s
  | unknown =>
    simp only [slopePair,slopeClaims,reduceCtorEq,false_and,or_self]
    cases uphillFirst m s <;> decide

/-- A literal strict-order implementation of both claims has no solution.
This does not preclude real-world coordination or a priority rule. -/
theorem strict_order_impossible (side u d m s : Fact)
    (opposed : slopePair side u d m s = (.yes,.yes)) (up down : Nat) :
    ¬ (( (slopePair side u d m s).1 = .yes → up < down) ∧
       ( (slopePair side u d m s).2 = .yes → down < up)) := by
  rw [opposed]
  exact fun h => Nat.lt_asymm (h.1 rfl) (h.2 rfl)

theorem meeting_checks (opposing median line slow right v p : Fact) :
    ((meetingScope opposing median line).both (meetingPrecautions slow right v p) = .yes ↔
      (opposing = .yes ∧ (median = .yes ∨ line = .yes)) ∧
        slow = .yes ∧ right = .yes ∧ v = .yes ∧ p = .yes) := by
  simp only [meetingScope,meetingPrecautions,bothYes,eitherYes]

theorem mountain_only (away side : Fact) :
    slopeClaims ⟨.yes,.no,.no,.yes,.unknown,.unknown,.unknown,.unknown,away⟩ side =
    (away,away.negate) := by cases side <;> cases away <;> decide

/-- Multiple applicable site features are disjunctive. An empty list is
reserved for a confirmed absence of relevant features. -/
@[legal_model] def siteBan (ban : Site → Fact) (sites : List Site) :=
  (sites.map ban).foldr Fact.either .no

@[legal_model] def turnCheck (sites : List Site) (u l traffic pedestrians : Fact) :=
  (harmonizedUTurnPermission u l (siteBan uTurnExcluded sites)).both
    (uTurnNoninterference traffic pedestrians)

@[legal_model] def reverseCheck (sites : List Site) (checked safe : Fact) :=
  (siteBan reverseExcluded sites).negate.both (reversePrecautions checked safe)

@[legal_auxiliary "地点禁用列表全为否引理"] private theorem site_clear (ban : Site → Fact) (sites : List Site) :
    siteBan ban sites = .no ↔ ∀ s ∈ sites, ban s = .no := by
  induction sites with
  | nil => simp [siteBan]
  | cons s sites ih =>
    change (ban s).either (siteBan ban sites) = .no ↔ _
    simp [eitherNo, ih]

theorem turn_clear (sites : List Site) (u l t p : Fact) :
    turnCheck sites u l t p = .yes ↔
      ((u = .no ∧ l = .no) ∧ ∀ s ∈ sites, uTurnExcluded s = .no) ∧ t = .no ∧ p = .no := by
  simp only [turnCheck,harmonizedUTurnPermission,uTurnBan,uTurnNoninterference,
    bothYes,negYes,eitherNo,site_clear]

theorem reverse_clear (sites : List Site) (checked safe : Fact) :
    reverseCheck sites checked safe = .yes ↔
      (∀ s ∈ sites, reverseExcluded s = .no) ∧ checked = .yes ∧ safe = .yes := by
  simp only [reverseCheck,reversePrecautions,bothYes,negYes,site_clear]

theorem uncertainty_controls :
    assessDistance ⟨.yes,gapAdequacy (some 10000) none⟩ = .unknownFacts ∧
    orderedReturn (some 1) none (some 3) = .unknown ∧
    orderedReturn (some 3) none (some 1) = .no ∧
    orderedReturn (some 2) (some 1) (some 3) = .no ∧
    slopePair .unknown .no .no .no .no = (.yes,.unknown) ∧
    beamDuties .yes .unknown .yes .yes = (.unknown,.yes) ∧
    turnCheck [.junction,.unknown] .no .no .no .no = .unknown ∧
    reverseCheck [.junction,.unknown] .yes .yes = .no ∧
    reverseCheck [.crosswalk,.unknown] .yes .yes = .unknown := by decide

@[legal_source] def sourceReg47 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 47, "1"⟩
  quotation := "机动车超车时，应当提前开启左转向灯、变换使用远、近光灯或者鸣喇叭。在没有道路中心线或者同方向只有1条机动车道的道路上，前车遇后车发出超车信号时，在条件许可的情况下，应当降低速度、靠右让路。后车应当在确认有充足的安全距离后，从前车的左侧超越，在与被超车辆拉开必要的安全距离后，开启右转向灯，驶回原车道。"

@[legal_source] def sourceReg48 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 48, "1"⟩
  quotation := "在没有中心隔离设施或者没有中心线的道路上，机动车遇相对方向来车时应当遵守下列规定：(一)减速靠右行驶，并与其他车辆、行人保持必要的安全距离；(二)在有障碍的路段，无障碍的一方先行；但有障碍的一方已驶入障碍路段而无障碍的一方未驶入时，有障碍的一方先行；(三)在狭窄的坡路，上坡的一方先行；但下坡的一方已行至中途而上坡的一方未上坡时，下坡的一方先行；(四)在狭窄的山路，不靠山体的一方先行；(五)夜间会车应当在距相对方向来车150米以外改用近光灯，在窄路、窄桥与非机动车会车时应当使用近光灯。"

@[legal_source] def sourceReg49 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 49, "1-2"⟩
  quotation := "机动车在有禁止掉头或者禁止左转弯标志、标线的地点以及在铁路道口、人行横道、桥梁、急弯、陡坡、隧道或者容易发生危险的路段，不得掉头。机动车在没有禁止掉头或者没有禁止左转弯标志、标线的地点可以掉头，但不得妨碍正常行驶的其他车辆和行人的通行。"

@[legal_source] def sourceReg50 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 50, "1"⟩
  quotation := "机动车倒车时，应当察明车后情况，确认安全后倒车。不得在铁路道口、交叉路口、单行路、桥梁、急弯、陡坡或者隧道中倒车。"

@[legal_model] def speedAcceptanceBinding :
    LegalModel ((Option Nat → Option Nat → Option Nat → Fact) ×
      (OvertakingFacts → Fact → Fact → Fact → Fact → Fact → Option Nat → Option Nat → Option Nat → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact × Fact) ×
      ((Site → Fact) → List Site → Fact) ×
      (List Site → Fact → Fact → Fact → Fact → Fact) ×
      (List Site → Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg47
     supporting :=
       [⟨sourceReg48, .relatedProvision, "窄坡障碍会车双向先行主张严格次序不可满足"⟩,
        ⟨sourceReg49, .relatedProvision, "掉头多地点析取禁用与不妨碍通行验收"⟩,
        ⟨sourceReg50, .relatedProvision, "倒车多地点析取禁用与察明安全验收"⟩]
     methods := [.literal]
     conclusion := "验收实施条例第47至50条超车驶回严格时序、窄坡障碍双向先行冲突不可满足性及掉头/倒车多地点特征组合验收。"
     scopeNote := "同一时钟比较拉开距离、右转向灯与驶回顺序；多地点特征按析取叠加。"
     externalFacts := ["超车三阶段时点、窄坡障碍位置与进入状态、掉头与倒车地点列表及安全确认。"] },
   (orderedReturn, passingCheck, slopePair, siteBan, turnCheck, reverseCheck)⟩

end CnLaw.Semantics.RoadTrafficSpeedAcceptance
