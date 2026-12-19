import CnLaw.Semantics.Administrative.RoadTraffic.Crossing
import CnLaw.Semantics.Administrative.RoadTraffic.JunctionReview
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 57–60 and Regulations 70–73. One non-motor vehicle, role and
manoeuvre at a time. Evaluate concurrent duties before priority. -/
namespace CnLaw.Semantics.RoadTrafficCycleAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficNonMotorUse
open RoadTrafficJunctionReview (riderDuty72 riderAge72)

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothY (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem eitherY (a b : Fact) :
    a.either b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理"] private theorem negY (a : Fact) :
    a.negate = .yes ↔ a = .no := by cases a <;> decide

/-- Law 57. Instantiate once per relevant safety provision. An absence
of breach of one provision does not certify general compliance. -/
@[legal_model] def safety57 (drivingOnRoad relevant breach : Fact) :=
  drivingOnRoad.both (relevant.both breach)

@[legal_model] def lane57 (drivingOnRoad laneExists : Fact) :=
  (drivingOnRoad.both laneExists, drivingOnRoad.both laneExists.negate)

theorem lane_and_safety (r l a b : Fact) :
    (safety57 r a b = .yes ↔ r = .yes ∧ a = .yes ∧ b = .yes) ∧
    ((lane57 r l).1 = .yes ↔ r = .yes ∧ l = .yes) ∧
    ((lane57 r l).2 = .yes ↔ r = .yes ∧ l = .no) := by
  simp only [safety57, lane57, bothY, negY, and_self]

/-- Law 58 applies according to actual location, not lane availability. -/
theorem speed_reference (v : Vehicle) (road lane : Fact) (n : Nat) :
    safety57 road .yes (speedViolation v lane (some n)) = .yes ↔
      road = .yes ∧ (v = .eBike ∨ v = .motorWheelchair) ∧ lane = .yes ∧ 15000 < n := by
  simp [safety57, bothY, speed_violation_iff]

theorem parking_iff (d a v p : Fact) :
    parkingViolation d a v p = .yes ↔
      (d = .yes ∧ a = .no) ∨ (d = .no ∧ (v = .yes ∨ p = .yes)) := by
  simp only [parkingViolation, eitherY, bothY, negY]

theorem general_controls :
    lane57 .yes .unknown = (.unknown,.unknown) ∧
    safety57 .yes .unknown .yes = .unknown ∧
    speedViolation .motorWheelchair .yes none = .unknown ∧
    speedViolation .eBike .unknown (some 15001) = .unknown ∧
    speedViolation .eBike .yes (some 15000) = .no ∧
    parkingViolation .no .unknown .no .unknown = .unknown := by decide

/-- Regulation 70(1). The direct branch presumes neither route exists
or the facility is inconvenient. Existence and inconvenience may coexist.
Push means dismount and push, straight means after confirming safety. -/
@[legal_model] def crossing70 (vehicle : RoadTrafficCrossing.Vehicle)
    (segment motorLane marked facility inconvenient pushed usedMarked usedFacility
      confirmed straight : Fact) :=
  let scope := vehicle.covered.both (segment.both motorLane)
  let route := (marked.both usedMarked).either (facility.both usedFacility)
  let fallback := (marked.negate.both facility.negate).either (facility.both inconvenient)
  (scope.both pushed.negate, (scope.both (marked.either facility)).both route.negate,
   (scope.both fallback).both (confirmed.both straight).negate)

theorem crossing_breaches (v : RoadTrafficCrossing.Vehicle) (s m w f i p x y c d : Fact) :
    let (push, route, direct) := crossing70 v s m w f i p x y c d
    let applies := v.covered = .yes ∧ s = .yes ∧ m = .yes
    (push = .yes ↔ applies ∧ p = .no) ∧
    (route = .yes ↔ (applies ∧ (w = .yes ∨ f = .yes)) ∧
      (w.both x).either (f.both y) = .no) ∧
    (direct = .yes ↔ (applies ∧ ((w = .no ∧ f = .no) ∨ (f = .yes ∧ i = .yes))) ∧
      c.both d = .no) := by
  simp only [crossing70, bothY, eitherY, negY, and_self]

/-- A crossing bicycle where a pedestrian facility is present. -/
@[legal_model] def crossingPair (marked inconvenient : Fact) : Fact × Fact :=
  (marked.either .yes, (marked.negate.both .no).either inconvenient)

theorem crossing_overlap (m i : Fact) :
    crossingPair m i = (.yes,.yes) ↔ i = .yes := by cases m <;> cases i <;> decide

/-- Regulation 70(2). Blocked means occupation prevents travel in the
non-motor lane. The same manoeuvre and affected part govern both roles. -/
@[legal_model] def borrowPair (blocked within adjacent borrowed encounter : Fact) : Fact × Fact :=
  let allowed := blocked.both (within.both adjacent)
  (allowed, allowed.both (borrowed.both encounter))

@[legal_model] def returnBreach (borrowedForOccupation past returnedPromptly : Fact) :=
  (borrowedForOccupation.both past).both returnedPromptly.negate

theorem borrowing_iff (b w a r e : Fact) :
    ((borrowPair b w a r e).1 = .yes ↔ b = .yes ∧ w = .yes ∧ a = .yes) ∧
    ((borrowPair b w a r e).2 = .yes ↔
      (b = .yes ∧ w = .yes ∧ a = .yes) ∧ (r = .yes ∧ e = .yes)) := by
  simp only [borrowPair, bothY, and_self]

theorem return_iff (r p t : Fact) :
    returnBreach r p t = .yes ↔ (r = .yes ∧ p = .yes) ∧ t = .no := by
  simp only [returnBreach, bothY, negY]

theorem pair_alignment (marked inconvenient : Fact) :
    let (route, direct) := crossingPair marked inconvenient
    crossing70 .bicycle .yes .yes marked .yes inconvenient .yes .no .no .no .yes =
      (.no,route,direct) := by
  cases marked <;> cases inconvenient <;> decide

open RoadTrafficBorrowing (assess assessCondition TrafficScenario)
theorem pilot_alignment (s : TrafficScenario) :
    let (permitted, mustYield) :=
      borrowPair s.lane.blockedByOccupationFact s.progress.within s.adjacentMotorLane
        s.borrowedForThisOccupation s.motorEncountersThisBorrowing
    assessCondition s.context permitted = assess s .borrowAdjacentMotorLane ∧
    assessCondition s.context mustYield = assess s .slowAndYield ∧
    assessCondition s.context (s.borrowedForThisOccupation.both s.progress.past) =
      assess s .promptlyReturnToNonMotorLane := by
  exact ⟨rfl,rfl,rfl⟩

theorem crossing_controls :
    crossing70 .tricycle .yes .yes .no .yes .yes .yes .no .yes .no .yes = (.no,.no,.yes) ∧
    crossing70 .other .yes .yes .no .no .no .no .no .no .no .no = (.no,.no,.no) ∧
    crossing70 .electricBicycle .yes .yes .no .no .no .yes .no .no .unknown .yes =
      (.no,.no,.unknown) ∧
    borrowPair .yes .yes .yes .unknown .yes = (.yes,.unknown) ∧
    borrowPair .yes .no .yes .yes .yes = (.no,.no) ∧
    returnBreach .yes .yes .no = .yes ∧ returnBreach .yes .yes .unknown = .unknown := by decide

/-- Millimetres. Height from ground, bicycle sides from handlebars,
other sides from body. Front excess from wheel or shaft, rear from body.
For tricycles and handcarts use total length excess over body. -/
theorem cargo_limits (v : Vehicle) (h l r f b t : Nat) :
    cargoViolation v ⟨some h,some l,some r,some f,some b,some t⟩ = .yes ↔
      match v with
      | .bicycle | .eBike | .motorWheelchair =>
        1500 < h ∨ 150 < l ∨ 150 < r ∨ 0 < f ∨ 300 < b
      | .tricycle | .handcart => 2000 < h ∨ 200 < l ∨ 200 < r ∨ 1000 < t
      | .animalCart => 2500 < h ∨ 200 < l ∨ 200 < r ∨ 0 < f ∨ 1000 < b := by
  cases v <;> simp only [cargoViolation, eitherY, excess_iff]

theorem passenger_delegation (provincialGovernment localFacts : Fact) :
    bicyclePassengerRuleMandate provincialGovernment localFacts = .yes ↔
      provincialGovernment = .yes ∧ localFacts = .yes := bothY _ _

/-- The event input means the named prohibited conduct or omission of
the named duty, including acting without the required qualification. -/
@[legal_model] def riderBreach (road : Fact) (v : Vehicle) (turn passing : Fact) (r : RiderRule)
    (event : Fact) := (riderDuty72 road v turn passing r).both event

theorem conduct72 (road : Fact) (v : Vehicle) (turn passing : Fact) (r : RiderRule) (e : Fact) :
    riderBreach road v turn passing r e = .yes ↔
      road = .yes ∧ e = .yes ∧ v ≠ .animalCart ∧ v ≠ .handcart ∧
      match r with
      | .slowBeforeTurn | .handSignalBeforeTurn | .noAbruptTurn => turn = .yes
      | .noImpedimentOvertaking => passing = .yes
      | .noUnicycle | .noMultiRiderBicycle => v = .bicycle
      | .lowerLimbDisabilityRequired => v = .motorWheelchair
      | .noAddedPower => v = .bicycle ∨ v = .tricycle
      | _ => True := by
  cases v <;> cases r <;>
    simp [riderBreach, riderDuty72, riderRuleApplies, bothY, and_comm, and_assoc]

theorem cargo_rider_controls :
    cargoViolation .animalCart ⟨some 2500,some 200,some 200,some 0,some 1000,none⟩ = .no ∧
    cargoViolation .tricycle ⟨some 2000,some 200,some 200,none,none,none⟩ = .unknown ∧
    bicyclePassengerRuleMandate .yes .unknown = .unknown ∧
    riderAge72 .yes .bicycle none = .unknown ∧
    riderBreach .yes .eBike .unknown .no .slowBeforeTurn .yes = .unknown ∧
    riderBreach .yes .tricycle .no .no .noAddedPower .yes = .yes := by decide

/-- Law 60. One handler. A crossing requires both dismounting and
leading. Tethering is assessed even for prohibited departures. -/
@[legal_model] def cart60 (trained crossing dismounted leading leaves tied : Fact) :=
  (trained.negate, crossing.both (dismounted.both leading).negate, untiedOnLeaving leaves tied)

theorem cart60_iff (t c d l e s : Fact) :
    let (untrained, crossing, leaving) := cart60 t c d l e s
    (untrained = .yes ↔ t = .no) ∧
    (crossing = .yes ↔ c = .yes ∧ d.both l = .no) ∧
    (leaving = .yes ↔ e = .yes ∧ s = .no) := by
  simp only [cart60, untiedOnLeaving, bothY, negY, and_self]

/-- Regulation 73 alone. Constrain leading for two-wheel carts to
listed sections under item 3. Law 60's crossing duty remains independent. -/
@[legal_model] def cart73 (road : Fact) (seg : Section) (two young parking : Fact) (rule : CartRule) :=
  road.both (cartRuleApplies seg two .no young parking rule)

theorem cart73_iff (road : Fact) (s : Section) (t y p : Fact) (r : CartRule) :
    cart73 road s t y p r = .yes ↔ road = .yes ∧
      match r with
      | .noOvertaking => noAnimalOvertaking s = .yes
      | .leadOnFoot => t = .yes ∧ noAnimalOvertaking s = .yes
      | .tetherYoung => y = .yes
      | .setBrake | .tetherWhenParking => p = .yes
      | _ => True := by
  cases r <;> simp [cart73, cartRuleApplies, bothY, eitherY]

theorem cart_age (road : Fact) (n : Nat) :
    road.both (underAge .animalCart (some n)) = .yes ↔ road = .yes ∧ n < 16 := by
  rw [bothY, underage_iff .animalCart n 16 rfl]

theorem cart_controls :
    cart60 .yes .yes .yes .no .yes .yes = (.no,.yes,.no) ∧
    cart73 .yes .ordinary .yes .no .yes .noDeparture = .yes ∧
    cart73 .no .junction .yes .yes .yes .leadOnFoot = .no ∧
    cart73 .yes (.narrowRoadOrBridge none) .yes .no .yes .leadOnFoot = .unknown ∧
    cart73 .yes .ordinary .no .unknown .no .tetherYoung = .unknown ∧
    cart73 .yes .ordinary .no .no .yes .setBrake = .yes ∧
    cart73 .yes .ordinary .no .no .yes .tetherWhenParking = .yes := by decide

@[legal_source] def sourceLaw57 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 57, "1"⟩
  quotation := "驾驶非机动车在道路上行驶应当遵守有关交通安全的规定。非机动车应当在非机动车道内行驶；在没有非机动车道的道路上，应当靠车行道的右侧行驶。"

@[legal_source] def sourceLaw60 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 60, "1"⟩
  quotation := "驾驭畜力车，应当使用驯服的牲畜；驾驭畜力车横过道路时，驾驭人应当下车牵引牲畜；驾驭人离开车辆时，应当拴系牲畜。"

@[legal_source] def sourceReg70 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 70, "1-2"⟩
  quotation := "驾驶自行车、电动自行车、三轮车在路段上横过机动车道，应当下车推行，有人行横道或者行人过街设施的，应当从人行横道或者行人过街设施通过；没有人行横道、没有行人过街设施或者不便使用行人过街设施的，在确认安全后直行通过。因非机动车道被占用无法在本车道内行驶的非机动车，可以在受阻的路段借用相邻的机动车道行驶，并在驶过被占用路段后迅速驶回非机动车道。机动车遇此情况应当减速让行。"

@[legal_source] def sourceReg72 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 72, "1"⟩
  quotation := "在道路上驾驶自行车、三轮车、电动自行车、残疾人机动轮椅车应当遵守下列规定：(一)驾驶自行车、三轮车必须年满12周岁；(二)驾驶电动自行车和残疾人机动轮椅车必须年满16周岁；(三)不得醉酒驾驶；(四)转弯前应当减速慢行，伸手示意，不得突然猛拐，超越前车时不得妨碍被超越的车辆行驶；(五)不得牵引、攀扶车辆或者被其他车辆牵引，不得双手离把或者手中持物；(六)不得扶身并行、互相追逐或者曲折竞驶；(七)不得在道路上骑独轮自行车或者2人以上骑行的自行车；(八)非下肢残疾的人不得驾驶残疾人机动轮椅车；(九)自行车、三轮车不得加装动力装置；(十)不得在道路上学习驾驶非机动车。"

@[legal_source] def sourceReg73 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 73, "1"⟩
  quotation := "在道路上驾驭畜力车应当年满16周岁，并遵守下列规定：(一)不得醉酒驾驭；(二)不得并行，驾驭人不得离开车辆；(三)行经繁华路段、交叉路口、铁路道口、人行横道、急弯路、宽度不足4米的窄路或者窄桥、陡坡、隧道或者容易发生危险的路段，不得超车。驾驭两轮畜力车应当下车牵引牲畜；(四)不得使用未经驯服的牲畜驾车，随车幼畜须拴系；(五)停放车辆应当拉紧车闸，拴系牲畜。"

@[legal_model] def lawCycleAcceptanceBinding :
    LegalModel ((Fact → Fact → Fact → Fact) × (Fact → Fact → Fact × Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact → Fact × Fact × Fact)) :=
  ⟨{ source := sourceLaw57
     supporting := [⟨sourceLaw60, .relatedProvision, "畜力车驯服、横过下车牵引与离开拴系"⟩]
     methods := [.literal]
     conclusion := "验收道交法第57条非机动车遵守安全规定及分道/靠右通行，与第60条畜力车三项基本义务。"
     scopeNote := "每项规定独立实例化，单条未违背不推出整体合规。"
     externalFacts := ["是否在道路上行驶、非机动车道存在性、具体安全规范违背及畜力车横过/离开事实。"] },
   (safety57, lane57, cart60)⟩

@[legal_model] def reg70AcceptanceBinding :
    LegalModel ((RoadTrafficCrossing.Vehicle → Fact → Fact → Fact → Fact → Fact → Fact →
      Fact → Fact → Fact → Fact → Fact × Fact × Fact) ×
      (Fact → Fact → Fact × Fact) ×
      (Fact → Fact → Fact → Fact → Fact → Fact × Fact) ×
      (Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceReg70
     methods := [.literal]
     conclusion := "验收实施条例第70条第1款横过机动车道三项义务与不便使用兜底重叠，及第2款借道许可、机动车减速让行与迅速驶回违背。"
     scopeNote := "第70条第2款模型与试点 Borrowing 模块逐项对齐。"
     externalFacts := ["车型、路段横过事实、人行横道与过街设施便利性、受阻借道及驶回事实。"] },
   (crossing70, crossingPair, borrowPair, returnBreach)⟩

@[legal_model] def reg7273AcceptanceBinding :
    LegalModel ((Fact → Vehicle → Fact → Fact → RiderRule → Fact → Fact) ×
      (Fact → Section → Fact → Fact → Fact → CartRule → Fact)) :=
  ⟨{ source := sourceReg72
     supporting := [⟨sourceReg73, .relatedProvision, "畜力车在道路上驾驭规则验收"⟩]
     methods := [.literal]
     conclusion := "验收实施条例第72条十项驾驶行为违背与第73条畜力车在途规则适用条件。"
     scopeNote := "第73条第3项两轮下车牵引按列举路段限定，与道交法第60条横过道路下车牵引分开评估。"
     externalFacts := ["是否在道路上、车型、具体行为发生事实、路段特征与畜力车特征。"] },
   (riderBreach, cart73)⟩

end CnLaw.Semantics.RoadTrafficCycleAcceptance
