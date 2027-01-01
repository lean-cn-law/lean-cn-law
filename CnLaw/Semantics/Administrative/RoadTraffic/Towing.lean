import CnLaw.Semantics.Administrative.RoadTraffic.ExpresswayIncident
import CnLaw.Kernel.LegalModel.Attributes

/-! Regulations 56 (trailers) and 61 (disabled vehicles), with Law 67 and
68(2). The vehicle class, equipment, mode of recovery and expressway access
are separate checks. No individual test establishes permission to travel. -/
namespace CnLaw.Semantics.RoadTrafficTowing

open RoadTrafficBorrowing (Fact)
open RoadTrafficExpresswayAccess (entryForbidden)
open RoadTrafficExpresswayIncident (Facts TowingVehicle approvedTowingVehicle dutyTrigger)

@[legal_auxiliary "三值上界比较辅助函数"] private def atMost (actual limit : Option Nat) : Fact :=
  match actual, limit with
  | some x, some y => if x ≤ y then .yes else .no
  | _, _ => .unknown

/-- Mutually exclusive classifications. A low-speed truck is classified
under the explicit exclusion rather than the general truck category. -/
@[legal_model, legal_non_action] inductive Puller where
  | truck | semiTractor | tractor | smallPassengerCar
  | largeOrMediumPassengerCar | lowSpeedTruck | threeWheeler | other | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "实施条例第56条第2款其他机动车禁止牵引挂车兜底类别"] Puller.other
attribute [legal_auxiliary "牵引车类别未知时的三值认识边界"] Puller.unknown

@[legal_model] structure Trailer where
  count : Option Nat
  equipmentMeetsStandards : Fact
  caravan : Fact
  grossMassG : Option Nat
  carryingPeople : Fact
  trailerPayloadCapacityG : Option Nat
  truckPayloadCapacityG : Option Nat

/-- In a proposed towing operation, item 1 calls for one trailer with
compliant lighting/signalling, brakes, coupling, safeguards and other equipment.
In item 2, "以下" includes 700 kg. Gross mass is distinct from payload capacity.
The main reading extends the last sentence of item 2 to every listed puller.
See itemTwoOnly for the competing reading confined to small passenger cars.
Unknown puller class leaves the assessment undetermined. -/
@[legal_model] def trailerConditions (p : Puller) (t : Trailer) : Fact :=
  let one := match t.count with
    | some n => if n = 1 then Fact.yes else .no
    | none => .unknown
  let equipped := (one.both t.equipmentMeetsStandards).both t.carryingPeople.negate
  match p with
  | .truck => equipped.both (atMost t.trailerPayloadCapacityG t.truckPayloadCapacityG)
  | .semiTractor | .tractor => equipped
  | .smallPassengerCar =>
      (t.caravan.either (atMost t.grossMassG (some 700000))).both t.carryingPeople.negate
  | .unknown => .unknown
  | _ => .no

theorem trailer_carrying_people_forbidden (p : Puller) (t : Trailer)
    (hp : p ≠ .unknown) (hc : t.carryingPeople = .yes) :
    trailerConditions p t = .no := by
  cases p with
  | truck =>
      simp only [trailerConditions, hc]
      generalize (match t.count with | some n => if n = 1 then Fact.yes else .no | none => .unknown) = c
      cases c <;> cases t.equipmentMeetsStandards <;>
        cases atMost t.trailerPayloadCapacityG t.truckPayloadCapacityG <;> decide
  | semiTractor | tractor =>
      simp only [trailerConditions, hc]
      generalize (match t.count with | some n => if n = 1 then Fact.yes else .no | none => .unknown) = c
      cases c <;> cases t.equipmentMeetsStandards <;> decide
  | smallPassengerCar =>
      simp only [trailerConditions, hc]
      cases t.caravan <;> cases atMost t.grossMassG (some 700000) <;> decide
  | unknown => exact False.elim (hp rfl)
  | largeOrMediumPassengerCar | lowSpeedTruck | threeWheeler | other => rfl

@[legal_auxiliary "牵引挂车基准示例常量"] private def sample : Trailer :=
  ⟨some 1, .yes, .no, some 700000, .no, some 300000, some 300000⟩

theorem noncaravan_limit_iff (t : Trailer) (g : Nat) :
    trailerConditions .smallPassengerCar
      { t with caravan := .no, carryingPeople := .no, grossMassG := some g } = .yes ↔
        g ≤ 700000 := by
  by_cases h : g ≤ 700000 <;>
    simp [trailerConditions, atMost, h, Fact.either, Fact.both, Fact.negate]

theorem tractor_entry_independent (t : Trailer) :
    trailerConditions .tractor t = .yes → entryForbidden .expressway .tractor = .yes := by
  intro _
  rfl

example : trailerConditions .truck sample = .yes ∧
    trailerConditions .truck { sample with trailerPayloadCapacityG := some 299999 } = .yes ∧
    trailerConditions .truck { sample with trailerPayloadCapacityG := some 300001 } = .no ∧
    trailerConditions .truck { sample with carryingPeople := .yes } = .no ∧
    trailerConditions .truck { sample with carryingPeople := .unknown } = .unknown ∧
    trailerConditions .semiTractor { sample with count := some 2 } = .no ∧
    trailerConditions .semiTractor { sample with carryingPeople := .yes } = .no ∧
    trailerConditions .tractor { sample with count := some 0 } = .no ∧
    trailerConditions .tractor { sample with equipmentMeetsStandards := .no } = .no ∧
    trailerConditions .tractor { sample with carryingPeople := .yes } = .no ∧
    trailerConditions .tractor sample = .yes ∧ entryForbidden .expressway .tractor = .yes ∧
    trailerConditions .lowSpeedTruck sample = .no ∧
    trailerConditions .largeOrMediumPassengerCar sample = .no ∧
    trailerConditions .threeWheeler sample = .no ∧ trailerConditions .other sample = .no := by decide

example : trailerConditions .smallPassengerCar { sample with grossMassG := some 699999 } = .yes ∧
    trailerConditions .smallPassengerCar sample = .yes ∧
    trailerConditions .smallPassengerCar { sample with grossMassG := some 700001 } = .no ∧
    trailerConditions .smallPassengerCar { sample with caravan := .yes, grossMassG := some 700001 } = .yes ∧
    trailerConditions .smallPassengerCar { sample with caravan := .yes, carryingPeople := .yes } = .no ∧
    trailerConditions .smallPassengerCar { sample with grossMassG := none } = .unknown := by decide

/-- Art. 61(1) concerns a disabled motor vehicle under tow. -/
@[legal_model] def softDistanceOK : Option Nat → Fact
  | some mm => if 4000 < mm ∧ mm < 10000 then .yes else .no
  | none => .unknown

@[legal_model, legal_non_action] inductive Link where
  | soft | rigid | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "牵引连接方式未知时的三值认识边界"] Link.unknown

@[legal_model] def connectionOK (link : Link) (distanceMm : Option Nat) (brakesFailed : Fact) : Fact :=
  match link with
  | .soft => (softDistanceOK distanceMm).both brakesFailed.negate
  | .rigid => .yes
  | .unknown => .unknown

@[legal_model] structure Tow where
  personsOtherThanDriver : Fact
  towedVehiclePullsTrailer : Fact
  towedWidthMm : Option Nat
  towingWidthMm : Option Nat
  link : Link
  distanceMm : Option Nat
  brakesFailed : Fact
  towingHazardsOn : Fact
  towedHazardsOn : Fact

@[legal_model] def towConditions (t : Tow) : Fact :=
  (t.personsOtherThanDriver.either t.towedVehiclePullsTrailer).negate.both
    ((atMost t.towedWidthMm t.towingWidthMm).both
      ((connectionOK t.link t.distanceMm t.brakesFailed).both
        (t.towingHazardsOn.both t.towedHazardsOn)))

theorem soft_distance_iff (mm : Nat) :
    softDistanceOK (some mm) = .yes ↔ 4000 < mm ∧ mm < 10000 := by
  by_cases h : 4000 < mm ∧ mm < 10000 <;> simp [softDistanceOK, h]

theorem failed_brakes_require_rigid (link : Link) (mm : Option Nat) :
    connectionOK link mm .yes = .yes ↔ link = .rigid := by
  cases link
  · unfold connectionOK
    cases softDistanceOK mm <;> decide
  · exact iff_of_true rfl rfl
  · simp [connectionOK]

/-- If operation of the disabled vehicle's flashers is physically impossible,
ordinary towing cannot meet all five item tests. Signal failure alone is
not assumed to establish this additional fact. -/
theorem no_unlit_tow (t : Tow) (off : t.towedHazardsOn = .no) :
    towConditions t = .no := by
  unfold towConditions
  rw [off]
  cases t.towingHazardsOn <;>
    cases connectionOK t.link t.distanceMm t.brakesFailed <;>
    cases atMost t.towedWidthMm t.towingWidthMm <;>
    cases (t.personsOtherThanDriver.either t.towedVehiclePullsTrailer).negate <;> decide

@[legal_auxiliary "牵引故障车基准示例常量"] private def towing : Tow :=
  ⟨.no,.no,some 1800,some 1800,.soft,some 5000,.no,.yes,.yes⟩

example : softDistanceOK (some 3999) = .no ∧ softDistanceOK (some 4000) = .no ∧
    softDistanceOK (some 4001) = .yes ∧ softDistanceOK (some 9999) = .yes ∧
    softDistanceOK (some 10000) = .no ∧ softDistanceOK (some 10001) = .no ∧
    softDistanceOK none = .unknown ∧ connectionOK .rigid none .yes = .yes ∧
    connectionOK .soft (some 5000) .yes = .no := by decide

example : towConditions towing = .yes ∧
    towConditions { towing with personsOtherThanDriver := .yes } = .no ∧
    towConditions { towing with towedVehiclePullsTrailer := .yes } = .no ∧
    towConditions { towing with towedWidthMm := some 1799 } = .yes ∧
    towConditions { towing with towedWidthMm := some 1801 } = .no ∧
    towConditions { towing with towingWidthMm := none } = .unknown ∧
    towConditions { towing with towingHazardsOn := .no } = .no ∧
    towConditions { towing with towedHazardsOn := .no } = .no := by decide

/-- Art. 61(2). Whether the operation constitutes 牵引 is a separate fact.
A motorcycle transported entirely as cargo is not classified by this check. -/
@[legal_model] def towingBan (isTraction truckCrane wheeledSpecialMachinery towingMotorcycle
    towedMotorcycle : Fact) : Fact :=
  isTraction.both (truckCrane.either (wheeledSpecialMachinery.either
    (towingMotorcycle.either towedMotorcycle)))

/-- Art. 61(3). A crash alone does not establish a breakdown. -/
@[legal_model] def specialistRequired (f : Facts) (steeringFailed lightingFailed signalFailed : Fact) : Fact :=
  f.breakdown.both (steeringFailed.either (lightingFailed.either signalFailed))

@[legal_auxiliary "跨道交法第68条第2款与实施条例第61条第3款的拖曳牵引车辆分类"] inductive Provider where
  | rescueOnly | ordinaryClearance | specialistClearance | other | unknown
  deriving DecidableEq, Repr

@[legal_model] def Provider.general : Provider → TowingVehicle
  | .rescueOnly => .rescue
  | .ordinaryClearance | .specialistClearance => .clearance
  | .other => .other
  | .unknown => .unknown

@[legal_model] def Provider.specialist : Provider → Fact
  | .specialistClearance => .yes
  | .unknown => .unknown
  | _ => .no

/-- Only the vehicle providing recovery is checked. A specialist clearance
vehicle qualifies as a clearance vehicle. Art. 61(3) also prescribes 拖曳. -/
@[legal_model] def providerBreach (f : Facts) (steeringFailed lightingFailed signalFailed : Fact)
    (provider : Provider) : Fact :=
  ((dutyTrigger f .useRescueOrClearanceVehicle).both
    (approvedTowingVehicle provider.general).negate).either
    ((specialistRequired f steeringFailed lightingFailed signalFailed).both
      provider.specialist.negate)

@[legal_model] def missingSpecialistDrag (f : Facts) (steering lighting signal usesDrag : Fact) : Fact :=
  (specialistRequired f steering lighting signal).both usesDrag.negate

theorem specialist_meets_both (f : Facts) (s l i : Fact) :
    providerBreach f s l i .specialistClearance = .no := by
  unfold providerBreach
  cases dutyTrigger f .useRescueOrClearanceVehicle <;>
    cases specialistRequired f s l i <;> decide

theorem specialist_necessary (f : Facts) (s l i : Fact)
    (required : specialistRequired f s l i = .yes) (p : Provider) :
    providerBreach f s l i p = .no ↔ p = .specialistClearance := by
  unfold providerBreach
  rw [required]
  cases dutyTrigger f .useRescueOrClearanceVehicle <;> cases p <;> decide

@[legal_auxiliary "高速公路故障牵引示例常量"] private def incident : Facts :=
  ⟨.expressway,.yes,.no,.yes,.yes,.yes⟩

example : dutyTrigger incident .useRescueOrClearanceVehicle = .yes ∧
    providerBreach incident .yes .no .no .rescueOnly = .yes ∧
    providerBreach incident .no .yes .no .ordinaryClearance = .yes ∧
    providerBreach incident .no .no .yes .specialistClearance = .no ∧
    missingSpecialistDrag incident .no .no .yes .no = .yes ∧
    providerBreach incident .no .no .no .rescueOnly = .no ∧
    providerBreach incident .no .no .no .other = .yes ∧
    providerBreach incident .unknown .no .no .rescueOnly = .unknown ∧
    providerBreach incident .yes .no .no .unknown = .unknown ∧
    specialistRequired { incident with breakdown := .no, trafficCrash := .yes } .yes .no .no = .no := by decide

example : towingBan .yes .yes .no .no .no = .yes ∧
    towingBan .yes .no .yes .no .no = .yes ∧
    towingBan .yes .no .no .yes .no = .yes ∧
    towingBan .yes .no .no .no .yes = .yes ∧
    towingBan .unknown .no .no .no .yes = .unknown ∧
    towingBan .no .no .no .no .yes = .no ∧
    dutyTrigger incident .useRescueOrClearanceVehicle = .yes := by decide

open Generated
@[legal_auxiliary "验证牵引挂车与故障车条文定位路径可解析"] theorem towing_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_56 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_56 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_56 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_56 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [1, 5]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_61 [3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_67 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_68 [2]).isSome = true := by decide

@[legal_source] def sourceReg56 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 56, "1-2"⟩
  quotation := "机动车牵引挂车应当符合下列规定：(一)载货汽车、半挂牵引车、拖拉机只允许牵引1辆挂车。挂车的灯光信号、制动、连接、安全防护等装置应当符合国家标准；(二)小型载客汽车只允许牵引旅居挂车或者总质量700千克以下的挂车。挂车不得载人；(三)载货汽车所牵引挂车的载质量不得超过载货汽车本身的载质量。大型、中型载客汽车，低速载货汽车，三轮汽车以及其他机动车不得牵引挂车。"

@[legal_source] def sourceReg61 : LawSource.SourceText where
  provision := ⟨.registered "road_traffic_safety_law_impl",
    "2017-10-07", ArticleId.ordinary 61, "1-3"⟩
  quotation := "牵引故障机动车应当遵守下列规定：(一)被牵引的机动车除驾驶人外不得载人，不得拖带挂车；(二)被牵引的机动车宽度不得大于牵引机动车的宽度；(三)使用软连接牵引装置时，牵引车与被牵引车之间的距离应当大于4米小于10米；(四)对制动失效的被牵引车，应当使用硬连接牵引装置牵引；(五)牵引车和被牵引车均应当开启危险报警闪光灯。汽车吊车和轮式专用机械车不得牵引车辆。摩托车不得牵引车辆或者被其他车辆牵引。转向或者照明、信号装置失效的故障机动车，应当使用专用清障车拖曳。"

@[legal_model] def reg56ModelBinding : LegalModel (Puller → Trailer → Fact) :=
  ⟨{ source := sourceReg56
     methods := [.literal, .systematic]
     conclusion := "实施条例第56条规定各类机动车牵引挂车台数、国标装置、小型客车700千克以下/旅居挂车、货车载质量上限。主模型把第（二）项末句的禁载人要求适用于各类获准牵引的车型。"
     scopeNote := "牵引车型未查明时保留未定。700千克以下含本数700000克；拖拉机牵引合标不免除高速公路禁入。"
     externalFacts := ["牵引车型、挂车数量与国标、旅居属性、总质量与载质量及是否载人。"] },
   trailerConditions⟩

/-- Hold equipment, count and weights fixed. Under the narrower reading,
item 1 has no passenger test, so use the neutral input for that test only. -/
@[legal_model] def itemTwoOnly : LegalModel (Puller → Trailer → Fact) :=
  ⟨{ source := { provision := ⟨.registered "road_traffic_safety_law_impl",
                       "2017-10-07", ArticleId.ordinary 56, "1.2"⟩
                 quotation := "(二)小型载客汽车只允许牵引旅居挂车或者总质量700千克以下的挂车。挂车不得载人；" }
     supporting := [⟨sourceReg56, .relatedProvision, "保留本条其余牵引条件，只改变第（二）项的适用范围。"⟩]
     methods := [.literal]
     conclusion := "对照读法仅在第（二）项的小型载客汽车分支检查挂车载人。"
     scopeNote := "仅检验句位对第56条的影响，不推出其他法源允许载人。"
     externalFacts := ["牵引车型、挂车数量与国标、旅居属性、总质量与载质量及是否载人。"] },
   fun p t => match p with
     | .truck | .semiTractor | .tractor => trailerConditions p { t with carryingPeople := .no }
     | _ => trailerConditions p t⟩

theorem passenger_scope_split (capacity : Nat) :
    let t := { sample with
      carryingPeople := Fact.yes
      trailerPayloadCapacityG := some capacity
      truckPayloadCapacityG := some capacity }
    trailerConditions .truck t = .no ∧ itemTwoOnly.expected .truck t = .yes ∧
    trailerConditions .smallPassengerCar t = .no ∧
    itemTwoOnly.expected .smallPassengerCar t = .no ∧
    trailerConditions .unknown t = .unknown ∧ itemTwoOnly.expected .unknown t = .unknown := by
  simp [sample, trailerConditions, itemTwoOnly, atMost, Fact.both, Fact.either, Fact.negate]

@[legal_model] def pullerScope : LegalModel (List Puller) :=
  ⟨reg56ModelBinding.reading,
    [.truck, .semiTractor, .tractor, .smallPassengerCar, .largeOrMediumPassengerCar, .lowSpeedTruck, .threeWheeler]⟩

@[legal_model] def pullerMapping : LegalModel.EnumerationMapping pullerScope :=
  { entries :=
      [("载货汽车", [.truck]),
       ("半挂牵引车", [.semiTractor]),
       ("拖拉机", [.tractor]),
       ("小型载客汽车", [.smallPassengerCar]),
       ("大型、中型载客汽车", [.largeOrMediumPassengerCar]),
       ("低速载货汽车", [.lowSpeedTruck]),
       ("三轮汽车", [.threeWheeler])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg61ModelBinding :
    LegalModel ((Option Nat → Fact) × (Link → Option Nat → Fact → Fact) × (Tow → Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact) × (Facts → Fact → Fact → Fact → Fact) ×
      (Provider → TowingVehicle) × (Provider → Fact) ×
      (Facts → Fact → Fact → Fact → Provider → Fact) ×
      (Facts → Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg61
     methods := [.literal]
     conclusion := "实施条例第61条规定牵引故障车五项条件（含软连接4至10米开区间与制动失效硬连接）、禁牵引车型及转向/照明/信号失效须专用清障车拖曳。"
     scopeNote := "仅在故障情形下触发第61条第3款专用清障车要求；单纯事故未成立故障时不自动触发。"
     externalFacts := ["被牵引车人员/挂车/宽度、连接方式与间距、制动与闪光灯、特种车型及转向照明信号失效事实。"] },
   (softDistanceOK, connectionOK, towConditions, towingBan, specialistRequired,
    Provider.general, Provider.specialist, providerBreach, missingSpecialistDrag)⟩

@[legal_model] def linkScope : LegalModel (List Link) :=
  ⟨reg61ModelBinding.reading, [.soft, .rigid]⟩

@[legal_model] def linkMapping : LegalModel.EnumerationMapping linkScope :=
  { entries :=
      [("软连接牵引装置", [.soft]),
       ("硬连接牵引装置", [.rigid])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficTowing
