import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Law 58–60 and Regulations 71–73. Inputs concern one identified vehicle.
A negative violation result concerns only the indicated rule. -/
namespace CnLaw.Semantics.RoadTrafficNonMotorUse

open RoadTrafficBorrowing (Fact TrafficScenario assess)

@[legal_model, legal_non_action] inductive Vehicle where
  | bicycle | eBike | motorWheelchair | tricycle | handcart | animalCart
  deriving DecidableEq, Repr

@[legal_model] def exceeds (cap : Nat) : Option Nat → Fact
  | some n => if cap < n then .yes else .no
  | none => .unknown

@[legal_model] def speedViolation (v : Vehicle) (inNonMotorLane : Fact) (metresPerHour : Option Nat) : Fact :=
  match v with
  | .eBike | .motorWheelchair => inNonMotorLane.both (exceeds 15000 metresPerHour)
  | _ => .no

theorem speed_violation_iff (v : Vehicle) (lane : Fact) (n : Nat) :
    speedViolation v lane (some n) = .yes ↔
      (v = .eBike ∨ v = .motorWheelchair) ∧ lane = .yes ∧ 15000 < n := by
  cases v <;> cases lane <;> by_cases h : 15000 < n <;> simp [speedViolation, exceeds, h, Fact.both]

/-- Compare actual travel in the borrowed motor lane with the preceding
non-motor lane. Borrowing permission alone cannot establish physical location.
The caller supplies a snapshot during the manoeuvre, not after return. -/
@[legal_model] def duringBorrow (s : TrafficScenario) : Fact :=
  match assess s .borrowAdjacentMotorLane with
  | .applies => if s.borrowedForThisOccupation = .yes then .yes else .unknown
  | _ => .unknown

theorem borrowing_scope_boundary (s : TrafficScenario) (n : Nat)
    (permission : assess s .borrowAdjacentMotorLane = .applies)
    (actual : s.borrowedForThisOccupation = .yes) :
    speedViolation .eBike (duringBorrow s).negate (some n) = .no ∧
    (speedViolation .eBike .yes (some n) = .yes ↔ 15000 < n) := by
  simp [duringBorrow, permission, actual, speed_violation_iff]
  rfl

-- Art. 59. In the absence of a designated place, test both forms of obstruction.
@[legal_model] def parkingViolation (designated atDesignated blocksVehicles blocksPedestrians : Fact) : Fact :=
  (designated.both atDesignated.negate).either
    (designated.negate.both (blocksVehicles.either blocksPedestrians))

theorem no_parking_place_iff (atPlace veh ped : Fact) :
    parkingViolation .no atPlace veh ped = .yes ↔ veh = .yes ∨ ped = .yes := by
  cases atPlace <;> cases veh <;> cases ped <;> decide

example : speedViolation .eBike .yes (some 14999) = .no ∧
    speedViolation .motorWheelchair .yes (some 15000) = .no ∧
    speedViolation .eBike .yes (some 15001) = .yes ∧
    speedViolation .eBike .no (some 15001) = .no ∧
    speedViolation .eBike .yes none = .unknown ∧
    parkingViolation .yes .no .no .no = .yes ∧
    parkingViolation .no .unknown .no .yes = .yes ∧
    parkingViolation .no .unknown .no .no = .no ∧
    parkingViolation .unknown .no .no .no = .unknown := by decide

/-- Art. 71. Millimetres above ground and nonnegative protrusions.
Lateral reference: handlebars in item 1, body otherwise. Longitudinal
reference: wheel/body (1), total excess over body length (2), shaft/body (3). -/
@[legal_model] structure Cargo where
  height : Option Nat
  left : Option Nat
  right : Option Nat
  front : Option Nat
  rear : Option Nat
  lengthExcess : Option Nat

@[legal_model] def cargoViolation (v : Vehicle) (c : Cargo) : Fact :=
  let (height, side, lengthViolation) := match v with
    | .bicycle | .eBike | .motorWheelchair =>
      (1500, 150, (exceeds 0 c.front).either (exceeds 300 c.rear))
    | .tricycle | .handcart => (2000, 200, exceeds 1000 c.lengthExcess)
    | .animalCart => (2500, 200, (exceeds 0 c.front).either (exceeds 1000 c.rear))
  (exceeds height c.height).either
    ((exceeds side c.left).either ((exceeds side c.right).either lengthViolation))

theorem excess_iff (limit n : Nat) : exceeds limit (some n) = .yes ↔ limit < n := by
  by_cases h : limit < n <;> simp [exceeds, h]

theorem bicycle_lateral_breach (c : Cargo) (h : exceeds 150 c.left = .yes ∨
    exceeds 150 c.right = .yes) : cargoViolation .bicycle c = .yes := by
  rcases h with h | h
  · simp only [cargoViolation, h]
    cases exceeds 1500 c.height <;> rfl
  · simp only [cargoViolation, h]
    cases exceeds 1500 c.height <;> cases exceeds 150 c.left <;> rfl

@[legal_model] def bicyclePassengerRuleMandate (provincialLevelGovernment basedOnLocalFacts : Fact) : Fact :=
  provincialLevelGovernment.both basedOnLocalFacts

@[legal_auxiliary "自行车载物合规边界示例常量"] private def bike : Cargo :=
  ⟨some 1500, some 150, some 150, some 0, some 300, none⟩
@[legal_auxiliary "三轮车人力车载物合规边界示例常量"] private def cart : Cargo :=
  ⟨some 2000, some 200, some 200, none, none, some 1000⟩
@[legal_auxiliary "畜力车载物合规边界示例常量"] private def animal : Cargo :=
  ⟨some 2500, some 200, some 200, some 0, some 1000, none⟩

example : cargoViolation .eBike bike = .no ∧
    cargoViolation .bicycle { bike with left := some 151, right := some 149 } = .yes ∧
    cargoViolation .motorWheelchair { bike with front := some 1 } = .yes ∧
    cargoViolation .eBike { bike with height := some 1501 } = .yes ∧
    cargoViolation .bicycle { bike with rear := some 301 } = .yes ∧
    cargoViolation .tricycle cart = .no ∧
    cargoViolation .handcart { cart with lengthExcess := some 1001 } = .yes ∧
    cargoViolation .tricycle { cart with height := some 2001 } = .yes ∧
    cargoViolation .animalCart animal = .no ∧
    cargoViolation .animalCart { animal with height := some 2501 } = .yes ∧
    cargoViolation .animalCart { animal with right := some 201 } = .yes ∧
    cargoViolation .animalCart { animal with rear := some 1001 } = .yes ∧
    cargoViolation .animalCart { animal with front := none } = .unknown ∧
    bicyclePassengerRuleMandate .yes .yes = .yes ∧
    bicyclePassengerRuleMandate .no .yes = .no := by decide

/-- Ages in completed years. No age rule is inferred here for handcarts. -/
@[legal_model] def minimumAge : Vehicle → Option Nat
  | .bicycle | .tricycle => some 12
  | .motorWheelchair | .eBike | .animalCart => some 16
  | .handcart => none

@[legal_model] def underAge (v : Vehicle) (age : Option Nat) : Fact :=
  match minimumAge v, age with
  | none, _ => .no
  | some n, some years => if years < n then .yes else .no
  | some _, none => .unknown

theorem underage_iff (v : Vehicle) (years n : Nat) (h : minimumAge v = some n) :
    underAge v (some years) = .yes ↔ years < n := by
  by_cases lt : years < n <;> simp [underAge, h, lt]

@[legal_auxiliary "实施条例第72条非机动车驾驶行为规则分派标签"] inductive RiderRule where
  | noDrunkDriving
  | slowBeforeTurn | handSignalBeforeTurn | noAbruptTurn | noImpedimentOvertaking
  | noTow | noClinging | noBeingTowed | noBothHandsOff | noHoldingObjects
  | noSupportingEachOtherAbreast | noChasing | noWeavingRace
  | noUnicycle | noMultiRiderBicycle
  | lowerLimbDisabilityRequired | noAddedPower | noLearning
  deriving DecidableEq, Repr

/-- Art. 72. Rules about specified forms of bicycle concern the bicycle
being ridden. The disability condition applies only to the motor wheelchair. -/
@[legal_model] def riderRuleApplies (v : Vehicle) (turning overtaking : Fact) (r : RiderRule) : Fact :=
  match v with
  | .animalCart | .handcart => .no
  | _ => match r with
    | .slowBeforeTurn | .handSignalBeforeTurn | .noAbruptTurn => turning
    | .noImpedimentOvertaking => overtaking
    | .noUnicycle | .noMultiRiderBicycle => if v = .bicycle then .yes else .no
    | .lowerLimbDisabilityRequired => if v = .motorWheelchair then .yes else .no
    | .noAddedPower => if v = .bicycle ∨ v = .tricycle then .yes else .no
    | _ => .yes

/-- The count concerns riders of the bicycle, not passengers carried
under the local rules referenced in Art. 71(2). -/
@[legal_model] def multiRiderBreach (riders : Option Nat) : Fact :=
  (riderRuleApplies .bicycle .unknown .unknown .noMultiRiderBicycle).both (exceeds 1 riders)

theorem multiple_riders_iff (n : Nat) :
    multiRiderBreach (some n) = .yes ↔ 2 ≤ n := by
  by_cases h : 1 < n
  · exact iff_of_true (by simp [multiRiderBreach, riderRuleApplies, exceeds, h, Fact.both]) h
  · exact iff_of_false (by simp [multiRiderBreach, riderRuleApplies, exceeds, h, Fact.both]) h

example : multiRiderBreach (some 1) = .no ∧ multiRiderBreach (some 2) = .yes ∧
    multiRiderBreach (some 3) = .yes ∧ multiRiderBreach none = .unknown := by decide

@[legal_auxiliary "实施条例第72条项号映射辅助函数"] def RiderRule.item : RiderRule → Nat
  | .noDrunkDriving => 3
  | .slowBeforeTurn | .handSignalBeforeTurn | .noAbruptTurn | .noImpedimentOvertaking => 4
  | .noTow | .noClinging | .noBeingTowed | .noBothHandsOff | .noHoldingObjects => 5
  | .noSupportingEachOtherAbreast | .noChasing | .noWeavingRace => 6
  | .noUnicycle | .noMultiRiderBicycle => 7
  | .lowerLimbDisabilityRequired => 8
  | .noAddedPower => 9
  | .noLearning => 10

example : underAge .bicycle (some 11) = .yes ∧ underAge .tricycle (some 12) = .no ∧
    underAge .bicycle (some 13) = .no ∧ underAge .motorWheelchair (some 15) = .yes ∧
    underAge .eBike (some 16) = .no ∧ underAge .animalCart (some 17) = .no ∧
    underAge .animalCart (some 15) = .yes ∧ underAge .animalCart (some 16) = .no ∧
    underAge .eBike none = .unknown ∧
    riderRuleApplies .bicycle .yes .no .handSignalBeforeTurn = .yes ∧
    riderRuleApplies .eBike .yes .no .noImpedimentOvertaking = .no ∧
    riderRuleApplies .motorWheelchair .no .no .lowerLimbDisabilityRequired = .yes ∧
    riderRuleApplies .tricycle .no .no .noAddedPower = .yes ∧
    riderRuleApplies .eBike .no .no .noAddedPower = .no ∧
    riderRuleApplies .bicycle .no .no .noMultiRiderBicycle = .yes ∧
    riderRuleApplies .handcart .no .no .noLearning = .no := by decide

/-- Law 60's precaution on departure does not confer permission to leave.
The regulation's on-road handling context is a separate factual input. -/
@[legal_model] def leavingBreach (handlingOnRoad leaves : Fact) : Fact := handlingOnRoad.both leaves

@[legal_model] def untiedOnLeaving (leaves tied : Fact) : Fact := leaves.both tied.negate

theorem tying_does_not_excuse_departure (leaves : Fact) :
    untiedOnLeaving leaves .yes = .no ∧ leavingBreach .yes leaves = leaves := by
  cases leaves <;> decide

theorem joint_compliance_iff (leaves tied : Fact) :
    (leavingBreach .yes leaves = .no ∧ untiedOnLeaving leaves tied = .no) ↔ leaves = .no := by
  cases leaves <;> cases tied <;> decide

@[legal_auxiliary "实施条例第73条第3项禁超车路段带宽度参数输入类型"] inductive Section where
  | busy | junction | levelCrossing | crosswalk | sharpBend | steepSlope | tunnel
  | otherDangerous | narrowRoadOrBridge (widthMm : Option Nat) | ordinary | unknown
  deriving DecidableEq, Repr

@[legal_model] def noAnimalOvertaking : Section → Fact
  | .ordinary => .no
  | .unknown | .narrowRoadOrBridge none => .unknown
  | .narrowRoadOrBridge (some w) => if w < 4000 then .yes else .no
  | _ => .yes

theorem narrow_road_iff (w : Nat) :
    noAnimalOvertaking (.narrowRoadOrBridge (some w)) = .yes ↔ w < 4000 := by
  by_cases h : w < 4000 <;> simp [noAnimalOvertaking, h]

@[legal_auxiliary "跨道交法第60条与实施条例第73条的畜力车驾驭规则分派标签"] inductive CartRule where
  | noDrunkHandling | noSideBySide | noDeparture | noOvertaking | leadOnFoot
  | useTrainedAnimals | tetherYoung | setBrake | tetherWhenParking
  deriving DecidableEq, Repr

/-- Within Art. 73 on-road handling. Interpret its item 3 second sentence
within the listed sections. Law 60 independently requires leading on foot
when crossing any road and requires trained animals throughout. -/
@[legal_model] def cartRuleApplies (road : Section) (twoWheels crossing youngPresent parking : Fact) :
    CartRule → Fact
  | .noOvertaking => noAnimalOvertaking road
  | .leadOnFoot => crossing.either (twoWheels.both (noAnimalOvertaking road))
  | .tetherYoung => youngPresent
  | .setBrake | .tetherWhenParking => parking
  | _ => .yes

theorem crossing_requires_leading (road : Section) (two young parked : Fact) :
    cartRuleApplies road two .yes young parked .leadOnFoot = .yes := by rfl

example : leavingBreach .yes .yes = .yes ∧ untiedOnLeaving .yes .yes = .no ∧
    untiedOnLeaving .yes .no = .yes ∧ leavingBreach .unknown .yes = .unknown ∧
    noAnimalOvertaking (.narrowRoadOrBridge (some 3999)) = .yes ∧
    noAnimalOvertaking (.narrowRoadOrBridge (some 4000)) = .no ∧
    noAnimalOvertaking (.narrowRoadOrBridge (some 4001)) = .no ∧
    noAnimalOvertaking (.narrowRoadOrBridge none) = .unknown ∧
    cartRuleApplies .junction .yes .no .no .no .leadOnFoot = .yes ∧
    cartRuleApplies .ordinary .yes .no .no .no .leadOnFoot = .no ∧
    cartRuleApplies .ordinary .no .yes .no .no .leadOnFoot = .yes ∧
    cartRuleApplies .ordinary .no .no .yes .no .tetherYoung = .yes ∧
    cartRuleApplies .ordinary .no .no .no .yes .setBrake = .yes ∧
    cartRuleApplies .ordinary .no .no .no .yes .tetherWhenParking = .yes := by decide

open Generated
@[legal_auxiliary "验证实施条例第72条各项定位路径可解析"] theorem rider_citations_resolve (r : RiderRule) :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_72 [1, r.item]).isSome = true := by
  cases r <;> decide

@[legal_auxiliary "验证非机动车通行条文定位路径可解析"] theorem nonmotor_citations_resolve :
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_58 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_59 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLaw.sec_60 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_71 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_71 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_71 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_71 [2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_72 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_72 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1, 1]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1, 2]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1, 3]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? corpusDigest? RoadTrafficSafetyLawImpl.sec_73 [1, 5]).isSome = true := by decide

@[legal_source] def sourceLaw58 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 58, "1"⟩
  quotation := "残疾人机动轮椅车、电动自行车在非机动车道内行驶时，最高时速不得超过十五公里。"

@[legal_source] def sourceLaw59 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 59, "1"⟩
  quotation := "非机动车应当在规定地点停放。未设停放地点的，非机动车停放不得妨碍其他车辆和行人通行。"

@[legal_source] def sourceLaw60 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 60, "1"⟩
  quotation := "驾驭畜力车，应当使用驯服的牲畜；驾驭畜力车横过道路时，驾驭人应当下车牵引牲畜；驾驭人离开车辆时，应当拴系牲畜。"

@[legal_source] def sourceReg71 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 71, "1-2"⟩
  quotation := "非机动车载物，应当遵守下列规定：(一)自行车、电动自行车、残疾人机动轮椅车载物，高度从地面起不得超过1.5米，宽度左右各不得超出车把0.15米，长度前端不得超出车轮，后端不得超出车身0.3米；(二)三轮车、人力车载物，高度从地面起不得超过2米，宽度左右各不得超出车身0.2米，长度不得超出车身1米；(三)畜力车载物，高度从地面起不得超过2.5米，宽度左右各不得超出车身0.2米，长度前端不得超出车辕，后端不得超出车身1米。自行车载人的规定，由省、自治区、直辖市人民政府根据当地实际情况制定。"

@[legal_source] def sourceReg72 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 72, "1"⟩
  quotation := "在道路上驾驶自行车、三轮车、电动自行车、残疾人机动轮椅车应当遵守下列规定：(一)驾驶自行车、三轮车必须年满12周岁；(二)驾驶电动自行车和残疾人机动轮椅车必须年满16周岁；(三)不得醉酒驾驶；(四)转弯前应当减速慢行，伸手示意，不得突然猛拐，超越前车时不得妨碍被超越的车辆行驶；(五)不得牵引、攀扶车辆或者被其他车辆牵引，不得双手离把或者手中持物；(六)不得扶身并行、互相追逐或者曲折竞驶；(七)不得在道路上骑独轮自行车或者2人以上骑行的自行车；(八)非下肢残疾的人不得驾驶残疾人机动轮椅车；(九)自行车、三轮车不得加装动力装置；(十)不得在道路上学习驾驶非机动车。"

@[legal_source] def sourceReg73 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 73, "1"⟩
  quotation := "在道路上驾驭畜力车应当年满16周岁，并遵守下列规定：(一)不得醉酒驾驭；(二)不得并行，驾驭人不得离开车辆；(三)行经繁华路段、交叉路口、铁路道口、人行横道、急弯路、宽度不足4米的窄路或者窄桥、陡坡、隧道或者容易发生危险的路段，不得超车。驾驭两轮畜力车应当下车牵引牲畜；(四)不得使用未经驯服的牲畜驾车，随车幼畜须拴系；(五)停放车辆应当拉紧车闸，拴系牲畜。"

@[legal_model] def lawNonMotorModelBinding :
    LegalModel ((Nat → Option Nat → Fact) × (Vehicle → Fact → Option Nat → Fact) ×
      (TrafficScenario → Fact) × (Fact → Fact → Fact → Fact → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw58
     supporting :=
       [⟨sourceLaw59, .relatedProvision, "非机动车停放规定地点及不妨碍通行规则"⟩,
        ⟨sourceLaw60, .relatedProvision, "畜力车驯服牲畜、横过下车牵引与离开拴系义务"⟩]
     methods := [.literal]
     conclusion := "道交法第58至60条规定电动自行车与残疾人机动轮椅车在非机动车道内15公里时速上限、非机动车停放及畜力车基本义务。"
     scopeNote := "第58条限速字面限定于“在非机动车道内行驶时”，借用相邻机动车道期间不触发该字面适用条件。"
     externalFacts := ["非机动车类别、是否在非机动车道内、行驶速度、借道状态、停放地点与妨碍事实、离开拴系事实。"] },
   (exceeds, speedViolation, duringBorrow, parkingViolation, untiedOnLeaving)⟩

@[legal_model] def reg71CargoModelBinding :
    LegalModel ((Vehicle → Cargo → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg71
     methods := [.literal]
     conclusion := "实施条例第71条规定三档非机动车载物尺寸上限（以毫米精确表示）及自行车载人省级立法授权。"
     scopeNote := "严格按毫米整数阈值比较，不引入浮点近似。"
     externalFacts := ["非机动车类别、载物高度与前后左右超出毫米数及省级制定主体与当地实际依据。"] },
   (cargoViolation, bicyclePassengerRuleMandate)⟩

@[legal_model] def vehicleScope : LegalModel (List Vehicle) :=
  ⟨reg71CargoModelBinding.reading, [.bicycle, .eBike, .motorWheelchair, .tricycle, .handcart, .animalCart]⟩

@[legal_model] def vehicleMapping : LegalModel.EnumerationMapping vehicleScope :=
  { entries :=
      [("自行车", [.bicycle]),
       ("电动自行车", [.eBike]),
       ("残疾人机动轮椅车", [.motorWheelchair]),
       ("三轮车", [.tricycle]),
       ("人力车", [.handcart]),
       ("畜力车", [.animalCart])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg72RiderModelBinding :
    LegalModel ((Vehicle → Option Nat) × (Vehicle → Option Nat → Fact) ×
      (Vehicle → Fact → Fact → RiderRule → Fact) × (Option Nat → Fact)) :=
  ⟨{ source := sourceReg72
     supporting := [⟨sourceReg73, .relatedProvision, "畜力车年满16周岁驾驭年龄与在途不得离开等规则"⟩]
     methods := [.literal]
     conclusion := "实施条例第72条规定非机动车驾驶最低年龄（12/16周岁）与十项行为规则，含2人以上骑行自行车限制。"
     scopeNote := "人力车不从第72/73条推定最低年龄；骑行人数与第71条第2款地方载人规则区分。"
     externalFacts := ["非机动车类别、驾驶人周岁年龄、转弯超车状态及骑行人数。"] },
   (minimumAge, underAge, riderRuleApplies, multiRiderBreach)⟩

@[legal_model] def reg73CartModelBinding :
    LegalModel ((Fact → Fact → Fact) × (Section → Fact) ×
      (Section → Fact → Fact → Fact → Fact → CartRule → Fact)) :=
  ⟨{ source := sourceReg73
     methods := [.literal]
     conclusion := "实施条例第73条规定畜力车在道路上驾驭不得离开车辆、4米窄路窄桥及危险路段禁超车、两轮下车牵引与停放拉闸拴系规则。"
     scopeNote := "道交法第60条离开时拴系要求不构成实施条例第73条第2项在道路上离开车辆的豁免。"
     externalFacts := ["是否在道路上驾驭、是否离开车辆、路段类别及宽度毫米数、是否两轮及横过/幼畜/停放事实。"] },
   (leavingBreach, noAnimalOvertaking, cartRuleApplies)⟩

end CnLaw.Semantics.RoadTrafficNonMotorUse
