import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayAccess
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 48–51, Regulations 54–55 and the expressway overlay in 83 and 85.
Each query concerns the same load, vehicle and instant. All lengths and
protrusions use millimetres and masses use grams. -/
namespace CnLaw.Semantics.RoadTrafficLoads

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpresswayAccess (Road passengerForbidden)

@[legal_model] def over (cap : Nat) : Option Nat → Fact
  | none => .unknown
  | some value => if cap < value then .yes else .no

theorem over_iff (cap n : Nat) : over cap (some n) = .yes ↔ cap < n := by
  by_cases h : cap < n <;> simp [over, h]

/-- Law 48(1) and Regulations 54(1) introductory constraints. The bed
test applies to a vehicle with a cargo body. -/
@[legal_model] def loadMassBreach (registeredCapacity : Nat) (actual : Option Nat) : Fact :=
  over registeredCapacity actual

@[legal_model] def generalLoadBreach (massBreach dimensionsBreach spillage scattering : Fact) : Fact :=
  (massBreach.either dimensionsBreach).either (spillage.either scattering)

@[legal_model] def bodyBreach (lengthExcess widthExcess : Option Nat) : Fact :=
  (over 0 lengthExcess).either (over 0 widthExcess)

@[legal_model] structure SpecialCargo where
  overLimit : Fact
  indivisible : Fact
  affectsSafety : Fact
  onHighway : Fact
  dangerous : Fact

@[legal_auxiliary "道交法第48条第2/3款超限与危险物品运载义务分派标签"] inductive CargoDuty where
  | trafficAuthorityTime | trafficAuthorityRoute | trafficAuthoritySpeed | conspicuousMark
  | complyWithHighwayLaw
  | priorPoliceApproval | designatedTime | designatedRoute | designatedSpeed
  | warningSign | necessarySafetyMeasures

/-- The Highway Law referral has its own condition. Dangerous cargo includes
the statutory examples and is classified externally. -/
@[legal_model] def cargoDuty (s : SpecialCargo) : CargoDuty → Fact
  | .trafficAuthorityTime | .trafficAuthorityRoute | .trafficAuthoritySpeed | .conspicuousMark =>
      (s.overLimit.both s.indivisible).both s.affectsSafety
  | .complyWithHighwayLaw => (s.overLimit.both s.indivisible).both s.onHighway
  | .priorPoliceApproval | .designatedTime | .designatedRoute | .designatedSpeed |
    .warningSign | .necessarySafetyMeasures => s.dangerous

theorem highway_referral_independent (s : SpecialCargo) (impact : Fact) :
    cargoDuty { s with affectsSafety := impact } .complyWithHighwayLaw =
    cargoDuty s .complyWithHighwayLaw := by rfl

/-- Mutually exclusive load profiles. Container means an actual container
load. Rack cargo is assessed under the separate paragraph below. -/
@[legal_model, legal_non_action] inductive CargoProfile where
  | heavyOrMediumTruckOrSemitrailer | container | other | motorcycle
  deriving DecidableEq, Repr

attribute [legal_auxiliary "实施条例第54条第1款第2项其他载货机动车"] CargoProfile.other

@[legal_model] def groundHeightCap : CargoProfile → Nat
  | .heavyOrMediumTruckOrSemitrailer => 4000
  | .container => 4200
  | .other => 2500
  | .motorcycle => 1500

@[legal_model] def tooHigh (profile : CargoProfile) (height : Option Nat) : Fact :=
  over (groundHeightCap profile) height

theorem ground_limit_iff (p : CargoProfile) (h : Nat) :
    tooHigh p (some h) = .yes ↔ groundHeightCap p < h := over_iff _ _

@[legal_auxiliary "实施条例第54条第1款第3项摩托车宽度超出输入类型"] inductive MotorcycleWidth where
  | twoWheels (leftHandlebarExcess rightHandlebarExcess : Option Nat)
  | threeWheels (bodyExcess : Option Nat)

@[legal_model] def motorcycleLoadBreach (height bodyLengthExcess : Option Nat) (width : MotorcycleWidth) : Fact :=
  let widthBreach := match width with
    | .twoWheels l r => (over 150 l).either (over 150 r)
    | .threeWheels excess => over 0 excess
  ((tooHigh .motorcycle height).either (over 200 bodyLengthExcess)).either widthBreach

@[legal_auxiliary "实施条例第54条第2款载客汽车载货位置输入类型"] inductive PassengerCarCargo where
  | externalRack (aboveRoof aboveGround : Option Nat)
  | internalTrunk | elsewhere | unknown

/-- Regulations 54(2) supplies a location and height test for Law 49's
passenger-vehicle cargo clause. Other specifications remain separate. -/
@[legal_model] def passengerCarCargoBreach : PassengerCarCargo → Fact
  | .externalRack roof ground => (over 500 roof).either (over 4000 ground)
  | .internalTrunk => .no
  | .elsewhere => .yes
  | .unknown => .unknown

theorem rack_breach_iff (roof ground : Nat) :
    passengerCarCargoBreach (.externalRack (some roof) (some ground)) = .yes ↔
      500 < roof ∨ 4000 < ground := by
  by_cases r : 500 < roof <;> by_cases g : 4000 < ground <;>
    simp [passengerCarCargoBreach, over, Fact.either, Fact.both, Fact.negate, r, g]

@[legal_auxiliary "超限与危险品示例常量"] private def special : SpecialCargo :=
  ⟨.yes, .yes, .no, .yes, .yes⟩

example : cargoDuty special .trafficAuthoritySpeed = .no ∧
    cargoDuty special .complyWithHighwayLaw = .yes ∧
    cargoDuty special .priorPoliceApproval = .yes ∧ cargoDuty special .warningSign = .yes ∧
    cargoDuty {special with affectsSafety := .yes} .conspicuousMark = .yes ∧
    cargoDuty {special with indivisible := .unknown} .complyWithHighwayLaw = .unknown ∧
    loadMassBreach 1000000 (some 1000000) = .no ∧ loadMassBreach 1000000 (some 1000001) = .yes ∧
    bodyBreach (some 0) (some 1) = .yes ∧ generalLoadBreach .no .no .yes .no = .yes := by decide

example : tooHigh .heavyOrMediumTruckOrSemitrailer (some 4000) = .no ∧
    tooHigh .heavyOrMediumTruckOrSemitrailer (some 4001) = .yes ∧
    tooHigh .container (some 4199) = .no ∧ tooHigh .container (some 4200) = .no ∧
    tooHigh .container (some 4201) = .yes ∧ tooHigh .other (some 2500) = .no ∧
    tooHigh .other (some 2501) = .yes ∧ tooHigh .other none = .unknown ∧
    motorcycleLoadBreach (some 1500) (some 200) (.twoWheels (some 150) (some 150)) = .no ∧
    motorcycleLoadBreach (some 1500) (some 200) (.twoWheels (some 149) (some 151)) = .yes ∧
    motorcycleLoadBreach (some 1501) (some 200) (.threeWheels (some 0)) = .yes ∧
    motorcycleLoadBreach (some 1500) (some 201) (.threeWheels (some 0)) = .yes ∧
    motorcycleLoadBreach (some 1500) (some 200) (.threeWheels (some 1)) = .yes := by decide

example : passengerCarCargoBreach (.externalRack (some 500) (some 4000)) = .no ∧
    passengerCarCargoBreach (.externalRack (some 501) (some 3999)) = .yes ∧
    passengerCarCargoBreach (.externalRack (some 499) (some 4001)) = .yes ∧
    passengerCarCargoBreach .internalTrunk = .no ∧ passengerCarCargoBreach .elsewhere = .yes ∧
    passengerCarCargoBreach (.externalRack none (some 4000)) = .unknown := by decide

/-- Law 49 literal headcount comparator. Counts are normalized to the same
passenger basis, excluding the driver from both capacity and attendance.
Exempt children have already been classified under the applicable fare rules. -/
@[legal_model] def lawHeadcountViolation (capacity counted exempt : Nat) : Fact :=
  over capacity (some (counted + exempt))

/-- Regulation 55(1), highway passenger coaches. The full-load test uses
non-exempt passengers. When only the combined count crosses capacity from
below, do not infer an unlimited exemption from the full-load sentence. -/
@[legal_model] def coachViolation (capacity counted exempt : Nat) : Fact :=
  if capacity < counted then .yes
  else if counted = capacity then over capacity (some (10 * exempt))
  else if capacity < counted + exempt then .unknown else .no

theorem full_coach_breach_iff (capacity exempt : Nat) :
    coachViolation capacity capacity exempt = .yes ↔ capacity < 10 * exempt := by
  simp [coachViolation, over_iff]

theorem full_coach_difference_iff (capacity exempt : Nat) :
    (lawHeadcountViolation capacity capacity exempt = .yes ∧
      coachViolation capacity capacity exempt = .no) ↔
      0 < exempt ∧ 10 * exempt ≤ capacity := by
  by_cases h : capacity < 10 * exempt <;>
    simp [lawHeadcountViolation, coachViolation, over, h] <;> omega

theorem partial_coach_unknown (capacity counted exempt : Nat)
    (partialLoad : counted < capacity) (combined : capacity < counted + exempt) :
    coachViolation capacity counted exempt = .unknown := by
  simp [coachViolation, Nat.not_lt.mpr (Nat.le_of_lt partialLoad), Nat.ne_of_lt partialLoad, combined]

example : coachViolation 9 9 1 = .yes ∧ coachViolation 10 10 1 = .no ∧
    coachViolation 11 11 1 = .no ∧ coachViolation 19 19 2 = .yes ∧
    coachViolation 20 20 1 = .no ∧ coachViolation 20 20 2 = .no ∧
    coachViolation 20 20 3 = .yes ∧ coachViolation 20 21 0 = .yes ∧
    coachViolation 20 19 1 = .no ∧ coachViolation 20 19 2 = .unknown ∧
    lawHeadcountViolation 20 20 2 = .yes := by decide

/-- Article 50 and Regulation 55(2) distinguish passengers from workers.
The need to carry workers activates a safety duty, without authorizing the trip. -/
@[legal_model] def freightPassengerBan (freightVehicle carryingPassengers : Fact) : Fact :=
  freightVehicle.both carryingPassengers

@[legal_model] def truckBodyPassengerBan (carryingPassengersInTruckBody : Fact) : Fact :=
  carryingPassengersInTruckBody

@[legal_model] def workerProtectionDuty (freightVehicle needsWorkersAboard : Fact) : Fact :=
  freightVehicle.both needsWorkersAboard

theorem freight_passenger_and_worker_iff (freight passengers workersNeeded : Fact) :
    (freightPassengerBan freight passengers = .yes ↔ freight = .yes ∧ passengers = .yes) ∧
    (workerProtectionDuty freight workersNeeded = .yes ↔
      freight = .yes ∧ workersNeeded = .yes) := by
  cases freight <;> cases passengers <;> cases workersNeeded <;> decide

@[legal_model] def workerOnCargoBan (loadAboveSideboards ridingOnGoods : Fact) : Fact :=
  loadAboveSideboards.both ridingOnGoods

/-- Temporary workers in a freight vehicle's cargo body only. This
permission is evaluated before applying a road-specific prohibition. -/
@[legal_model] def truckWorkerPermission (urban safeSpace : Fact) (workers : Nat) : Fact :=
  (urban.both safeSpace).both (if 1 ≤ workers ∧ workers ≤ 5 then .yes else .no)

@[legal_model] def truckWorkerBan (road : Road) (workers : Nat) : Fact :=
  passengerForbidden road (if 0 < workers then .yes else .no) .no

theorem worker_permission_iff (urban safe : Fact) (n : Nat) :
    truckWorkerPermission urban safe n = .yes ↔
      urban = .yes ∧ safe = .yes ∧ 1 ≤ n ∧ n ≤ 5 := by
  cases urban <;> cases safe <;> by_cases h : 1 ≤ n ∧ n ≤ 5 <;>
    simp [truckWorkerPermission, h, Fact.both]

theorem expressway_worker_ban (n : Nat) :
    truckWorkerBan .expressway n = .yes ↔ 0 < n := by
  by_cases h : 0 < n <;> simp [truckWorkerBan, passengerForbidden,
    RoadTrafficExpresswayAccess.regulationsSectionScope, Fact.both, Fact.either, Fact.negate, h]

theorem urban_expressway_overlap (safe : Fact) (n : Nat) :
    (truckWorkerPermission .yes safe n = .yes ∧ truckWorkerBan .urbanExpressway n = .yes) ↔
      safe = .yes ∧ 1 ≤ n ∧ n ≤ 5 := by
  rw [worker_permission_iff]
  have same : truckWorkerBan .urbanExpressway n = truckWorkerBan .expressway n := rfl
  rw [same, expressway_worker_ban]
  cases safe <;> simp <;> omega

example : freightPassengerBan .yes .yes = .yes ∧ truckBodyPassengerBan .yes = .yes ∧
    workerProtectionDuty .yes .yes = .yes ∧ workerOnCargoBan .yes .yes = .yes ∧
    truckWorkerPermission .yes .yes 0 = .no ∧ truckWorkerPermission .yes .yes 1 = .yes ∧
    truckWorkerPermission .yes .yes 5 = .yes ∧ truckWorkerPermission .yes .yes 6 = .no ∧
    truckWorkerPermission .yes .unknown 1 = .unknown ∧ truckWorkerBan .other 1 = .no ∧
    truckWorkerPermission .no .yes 1 = .no ∧ truckWorkerBan .expressway 1 = .yes ∧
    truckWorkerBan .urbanExpressway 1 = .yes := by decide

/-- Motorcycle passenger cases. Age is in completed years. -/
@[legal_model] def motorcycleBan (moped rearSeat : Fact) (age : Option Nat) : Fact :=
  let underTwelve : Fact := match age with
    | none => .unknown
    | some n => if n < 12 then .yes else .no
  moped.either (rearSeat.both underTwelve)

theorem motorcycle_age_iff (age : Nat) :
    motorcycleBan .no .yes (some age) = .yes ↔ age < 12 := by
  by_cases h : age < 12 <;> simp [motorcycleBan, h, Fact.both, Fact.either, Fact.negate]

theorem two_wheel_expressway_ban (age : Option Nat) (moped : Fact) :
    (motorcycleBan moped .yes age).either (passengerForbidden .expressway .no .yes) = .yes := by
  cases motorcycleBan moped .yes age <;> decide

@[legal_model, legal_non_action] inductive Occupant where
  | driver | passenger
  deriving DecidableEq, Repr

/-- Law 51. Belt applicability is determined by the referenced rules.
Each duty covers both roles in a moving vehicle. -/
@[legal_model] def occupantDuties (_ : Occupant) (moving beltApplicable motorcycle : Fact) : Fact × Fact :=
  (moving.both beltApplicable, moving.both motorcycle)

example : motorcycleBan .no .yes (some 11) = .yes ∧ motorcycleBan .no .yes (some 12) = .no ∧
    motorcycleBan .no .yes (some 13) = .no ∧ motorcycleBan .no .yes none = .unknown ∧
    motorcycleBan .yes .no none = .yes ∧ passengerForbidden .expressway .no .yes = .yes ∧
    occupantDuties .driver .yes .yes .no = (.yes, .no) ∧
    occupantDuties .passenger .yes .no .yes = (.no, .yes) ∧
    occupantDuties .passenger .no .yes .no = (.no, .no) := by decide

open RoadTrafficExpressway (ordinarySpeedRange withinSpeedRange speed_range_iff SpeedRange)

/-- Screen an individually specified maximum against an independently
applicable expressway range. A synthetic cap is not an actual permit. -/
@[legal_model] def cargoSpeedFeasible (bounds : SpeedRange) (cap : Nat) : Prop :=
  ∃ speed : Nat, withinSpeedRange speed bounds = true ∧ speed ≤ cap

theorem cargo_speed_feasible_iff (r : SpeedRange) (cap : Nat) :
    cargoSpeedFeasible r cap ↔
      r.minKmh.getD 0 * 1000 ≤ min (r.maxKmh * 1000) cap := by
  unfold cargoSpeedFeasible
  simp only [speed_range_iff]
  constructor
  · rintro ⟨v, ⟨lo, hi⟩, lim⟩
    omega
  · intro h
    exact ⟨r.minKmh.getD 0 * 1000, ⟨Nat.le_refl _, by omega⟩, by omega⟩

@[legal_model] def ordinaryTruckRange : SpeedRange :=
  ordinarySpeedRange .otherMotorVehicle .other ⟨none, none⟩

theorem truck_cap_boundary (cap : Nat) :
    cargoSpeedFeasible ordinaryTruckRange cap ↔ 60000 ≤ cap := by
  rw [cargo_speed_feasible_iff]
  change 60000 ≤ min 100000 cap ↔ _
  omega

example : cargoDuty ⟨.yes,.yes,.yes,.yes,.no⟩ .trafficAuthoritySpeed = .yes ∧
    ¬ cargoSpeedFeasible ordinaryTruckRange 59999 ∧
    cargoSpeedFeasible ordinaryTruckRange 60000 ∧
    cargoSpeedFeasible ordinaryTruckRange 60001 := by
  simp only [truck_cap_boundary]
  decide

open Generated
@[legal_auxiliary "验证载物载人条文定位路径可解析"] theorem load_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_48 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_48 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_48 [3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_49 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_50 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_50 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_51 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_54 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_54 [1,1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_54 [1,2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_54 [1,3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_54 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_55 [1,1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_55 [1,2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_55 [1,3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_83 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_85 [1]).isSome = true := by decide

@[legal_source] def sourceLaw48 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 48, "0"⟩
  quotation := "机动车载物应当符合核定的载质量，严禁超载；载物的长、宽、高不得违反装载要求，不得遗洒、飘散载运物。\n机动车运载超限的不可解体的物品，影响交通安全的，应当按照公安机关交通管理部门指定的时间、路线、速度行驶，悬挂明显标志。在公路上运载超限的不可解体的物品，并应当依照公路法的规定执行。\n机动车载运爆炸物品、易燃易爆化学物品以及剧毒、放射性等危险物品，应当经公安机关批准后，按指定的时间、路线、速度行驶，悬挂警示标志并采取必要的安全措施。"

@[legal_source] def sourceLaw49 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 49, "1"⟩
  quotation := "机动车载人不得超过核定的人数，客运机动车不得违反规定载货。"

@[legal_source] def sourceLaw50 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 50, "0"⟩
  quotation := "禁止货运机动车载客。\n货运机动车需要附载作业人员的，应当设置保护作业人员的安全措施。"

@[legal_source] def sourceLaw51 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 51, "1"⟩
  quotation := "机动车行驶时，驾驶人、乘坐人员应当按规定使用安全带，摩托车驾驶人及乘坐人员应当按规定戴安全头盔。"

@[legal_source] def sourceReg54 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 54, "1-2"⟩
  quotation := "机动车载物不得超过机动车行驶证上核定的载质量，装载长度、宽度不得超出车厢，并应当遵守下列规定：(一)重型、中型载货汽车，半挂车载物，高度从地面起不得超过4米，载运集装箱的车辆不得超过4.2米；(二)其他载货的机动车载物，高度从地面起不得超过2.5米；(三)摩托车载物，高度从地面起不得超过1.5米，长度不得超出车身0.2米。两轮摩托车载物宽度左右各不得超出车把0.15米；三轮摩托车载物宽度不得超过车身。载客汽车除车身外部的行李架和内置的行李箱外，不得载货。载客汽车行李架载货，从车顶起高度不得超过0.5米，从地面起高度不得超过4米。"

@[legal_source] def sourceReg55 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 55, "1"⟩
  quotation := "机动车载人应当遵守下列规定：(一)公路载客汽车不得超过核定的载客人数，但按照规定免票的儿童除外，在载客人数已满的情况下，按照规定免票的儿童不得超过核定载客人数的10%；(二)载货汽车车厢不得载客。在城市道路上，货运机动车在留有安全位置的情况下，车厢内可以附载临时作业人员1人至5人；载物高度超过车厢栏板时，货物上不得载人；(三)摩托车后座不得乘坐未满12周岁的未成年人，轻便摩托车不得载人。"

@[legal_model] def lawLoadsModelBinding :
    LegalModel ((Nat → Option Nat → Fact) × (Nat → Option Nat → Fact) ×
      (Fact → Fact → Fact → Fact → Fact) × (SpecialCargo → CargoDuty → Fact) ×
      (Nat → Nat → Nat → Fact) × (Fact → Fact → Fact) × (Fact → Fact → Fact) ×
      (SpeedRange → Nat → Prop) × SpeedRange) :=
  ⟨{ source := sourceLaw48
     supporting :=
       [⟨sourceLaw49, .relatedProvision, "核定人数与客运载货禁令"⟩,
        ⟨sourceLaw50, .relatedProvision, "货运机动车禁载客与附载作业人员安全措施"⟩]
     methods := [.literal]
     conclusion := "道交法第48至50条规定载物质量尺寸与不遗洒、超限与危险物品指定时间路线速度、核定人数与货运禁载客规则。"
     scopeNote := "指定最高速度与高速公路最低时速的可行性筛选仅作数值相容检验，不构成行政许可。"
     externalFacts := ["核定载质量、尺寸与遗洒、超限不可解体及危险品事实、核定人数与货运附载事实。"] },
   (over, loadMassBreach, generalLoadBreach, cargoDuty, lawHeadcountViolation,
    freightPassengerBan, workerProtectionDuty, cargoSpeedFeasible, ordinaryTruckRange)⟩

@[legal_model] def law51ModelBinding : LegalModel (Occupant → Fact → Fact → Fact → Fact × Fact) :=
  ⟨{ source := sourceLaw51
     methods := [.literal]
     conclusion := "道交法第51条规定行驶中驾驶人与乘坐人员按规定使用安全带及摩托车佩戴安全头盔。"
     scopeNote := "安全带适用范围按外部引用规定输入。"
     externalFacts := ["人员身份、车辆行驶状态、安全带适用性与是否摩托车。"] },
   occupantDuties⟩

@[legal_model] def occupantScope : LegalModel (List Occupant) :=
  ⟨law51ModelBinding.reading, [.driver, .passenger]⟩

@[legal_model] def occupantMapping : LegalModel.EnumerationMapping occupantScope :=
  { entries :=
      [("驾驶人", [.driver]),
       ("乘坐人员", [.passenger])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg54ModelBinding :
    LegalModel ((Option Nat → Option Nat → Fact) × (CargoProfile → Nat) ×
      (CargoProfile → Option Nat → Fact) × (Option Nat → Option Nat → MotorcycleWidth → Fact) ×
      (PassengerCarCargo → Fact)) :=
  ⟨{ source := sourceReg54
     methods := [.literal]
     conclusion := "实施条例第54条规定车厢长宽不超限、四档载物高度上限（4/4.2/2.5/1.5 m）、摩托车尺寸上限及客车行李架/行李箱限制。"
     scopeNote := "长度与高度均以毫米精确整数表示。"
     externalFacts := ["车型装载类别、高度/长度/宽度超出毫米数及客车载货位置。"] },
   (bodyBreach, groundHeightCap, tooHigh, motorcycleLoadBreach, passengerCarCargoBreach)⟩

@[legal_model] def cargoProfileScope : LegalModel (List CargoProfile) :=
  ⟨reg54ModelBinding.reading, [.heavyOrMediumTruckOrSemitrailer, .container, .motorcycle]⟩

@[legal_model] def cargoProfileMapping : LegalModel.EnumerationMapping cargoProfileScope :=
  { entries :=
      [("重型、中型载货汽车，半挂车", [.heavyOrMediumTruckOrSemitrailer]),
       ("集装箱", [.container]),
       ("摩托车", [.motorcycle])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg55ModelBinding :
    LegalModel ((Nat → Nat → Nat → Fact) × (Fact → Fact) × (Fact → Fact → Fact) ×
      (Fact → Fact → Nat → Fact) × (Road → Nat → Fact) × (Fact → Fact → Option Nat → Fact)) :=
  ⟨{ source := sourceReg55
     methods := [.literal]
     conclusion := "实施条例第55条规定公路客车满员免票儿童10%上限、货车车厢禁载客与城市道路1至5名临时作业人员及摩托车12周岁后座/轻便禁载人。"
     scopeNote := "城市快速路临时作业人员许可与实施条例第83/85条禁令的字面重叠单独刻画。"
     externalFacts := ["核定人数、计票与免票儿童人数、城市道路与安全位置、作业人数、轻便摩托车及后座年龄。"] },
   (coachViolation, truckBodyPassengerBan, workerOnCargoBan, truckWorkerPermission,
    truckWorkerBan, motorcycleBan)⟩

end CnLaw.Semantics.RoadTrafficLoads
