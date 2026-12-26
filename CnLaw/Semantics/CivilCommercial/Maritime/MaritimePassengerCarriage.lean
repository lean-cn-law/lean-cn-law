import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage — 海上旅客运输合同

来源：`corpus/maritime_law.md` 第五章（第一百零五至一百二十六条，
2025-10-28 修订本，2026-05-01 施行）。本模块覆盖第五章全部条文：合同定义与
主体（第一百零五至一百零八条）、运输期间与旅客义务（第一百零九至一百一十一条）、
承运人责任基础（第一百一十二至一百一十四条）、旅客赔偿限额与免责失权
（第一百一十五至一百一十七条）、责任主体与保险（第一百一十八至一百二十六条）。

## 核心规则与结论

**一、责任基础是过错责任加两类过错推定，没有货物运输的航海过失免责**。
第一百一十二条第一款以「受雇或者受委托的范围内的过错」为要件；第二款把举证
责任交给请求人；第三款对旅客人身伤亡、自带行李、旅客车辆所载行李，在沉没、
碰撞、搁浅、爆炸、火灾或者船舶缺陷六类事故下推定承运人有过错；第四款对
「其他行李」不论何种事故一律推定。与第四章第五十二条相比，本章没有「航海过失」
「火灾」等独立的免责事由列表：火灾在本章是过错推定的触发事故，不是免责事由。
第一百一十三条的旅客过失、故意与健康原因，才是承运人的免责或者减责事由。
模块以 `presumedFault`、`burdenOnClaimant`、`establishesFault` 表达这一结构，
并用 `no_nautical_fault_exemption_passenger_chapter` 对照 `MaritimeCargoCarriage.exemptIn`
（国际货物运输下航海过失免责为真）证明两章差异。

**二、旅客赔偿限额以百分之一计算单位记录**。第一百一十五条四项限额：
旅客人身伤亡每名旅客 175000 计算单位，自带行李每名旅客 1800 计算单位，
旅客车辆（含车载行李）每一车辆 10000 计算单位，其他行李每名旅客 2700 计算单位。
模块以 `175000 * 100` 等整数记录（即 0.01 SDR 为最小单位，与 `MaritimeCargoCarriage`
的记录口径一致），四项数额与严格排序分别由 `passenger_limits_values`、
`passenger_limits_strictly_ordered` 证明。免赔额只允许对车辆与其他行李约定，
上限分别是 300 与 135 计算单位；自带行李的 `deductibleCap` 为 0。赔偿时应当扣除
约定免赔额，`netOfDeductible` 证明扣除不会超过损失。书面约定可以突破限额，
`writtenHigherLimit` 证明约定只能上调、不能下调（与第一百零八条第二项呼应）。

**三、限额失权以自身故意或者轻率行为为限**。第一百一十六条第一款只针对承运人
本人的故意或者「明知可能造成损害而轻率地作为或者不作为」；第二款只针对受雇人、
代理人自己的同类行为。模块证明承运人的限额只因承运人自身行为丧失、受雇人的
限额只因受雇人自身行为丧失（`each_party_forfeits_only_by_own_conduct`）。

**四、告知期间**。第一百一十七条对明显损坏的通知时点为离船或者交还行李之时，
对不明显损坏与灭失为离船、交还或者应当交还之日起十五日内。模块复用
`MaritimeCore.periodElapsed` 的思想，以「次日起连续十五日」的闭区间口径写出
`inNoticeWindow`，证明第十五日在期间内、第十六日逾期；未及时通知且无相反证据的，
视为完整无损收到行李；联合检查或者检验免书面通知。

**五、责任主体与保险**。第一百一十八条至第一百二十三条的合同之诉与侵权之诉、
合同方与非合同方一律适用本章抗辩与限额，受雇人、代理人以行为在受雇或者受委托
范围内为条件；承运人委托实际承运人不减轻其对全程的责任，并对实际承运人行为
负责；实际承运人与承运人负连带责任；分别向各主体请求的赔偿总额受第一百一十五条
限额约束。第一百二十五条要求承运人或者实际承运人就旅客人身伤亡赔偿责任投保
或者取得财务保证；第一百二十六条赋予旅客直接请求权，承运人丧失限额不影响保险人
或者财务保证人援用限额，但保险人可以以故意为抗辩，并可以援用承运人除破产、
清算之外的理由。

## 解释空白

**保管贵重物品的限额档位未指明**。第一百一十四条第二款规定旅客与承运人约定
将货币、金银、珠宝、有价证券或者其他贵重物品交由承运人保管的，承运人「依据本法
第一百一十五条的规定承担赔偿责任」；但第一百一十五条的四项限额按「人身伤亡／
自带行李／车辆（含车载行李）／其他行李」分类，交给承运人保管的贵重物品
究竟归入自带行李（每名旅客 1800 计算单位）还是「其他行李」（每名旅客 2700 计算单位），
条文未明示。`deposited_valuables_limit_category_gap` 证明两种归类给出不同限额，
登记为 `interpretiveGap`，不作立法缺陷。

## 建模口径

1. 行为标准（「适合」「轻率」「明知可能造成损害」）与事实认定不进入模型，属外部事实。
2. 赔偿限额以 0.01 计算单位（百分之一 SDR）为单位的自然数记录。
3. 期间以自然数日记录，起算日为事件日，采「次日起连续十五日」的闭区间口径。
4. 第一百一十六条的「故意或者轻率」以布尔量表示，其认定属外部事实。
5. 第一百二十条至第一百二十四条中「受雇或者受委托的范围」「书面明确同意」等
   事实要件以布尔量表示。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage

/-! ## 一、合同定义、主体与条款效力（第一百零五至一百零八条） -/

/-- 第一百零五条：海上旅客运输合同以适合的船舶经海路运输旅客及其行李、由旅客支付票款为内容。 -/
@[legal_model]
def passengerContractOk (suitableShip viaSea fareDue : Bool) : Bool :=
  suitableShip && viaSea && fareDue

/-- 第一百零五条：合同成立要求船舶适合、经海路运输、旅客支付票款三项同时具备。 -/
theorem passenger_contract_requires_all_three (s v f : Bool) :
    passengerContractOk s v f = true ↔ s = true ∧ v = true ∧ f = true := by
  simp [passengerContractOk, and_assoc]

/-- 第一百零六条第三项：根据旅客运输合同运输的人是旅客；随船护送货物的人经承运人同意视为旅客。 -/
@[legal_model]
def isPassenger (underPassengerContract underCargoContract carrierConsent : Bool) : Bool :=
  underPassengerContract || (underCargoContract && carrierConsent)

/-- 第一百零六条第三项：随船护送货物的人视为旅客以承运人同意为条件。 -/
theorem goods_escort_requires_carrier_consent :
    isPassenger false true false = false ∧ isPassenger false true true = true := ⟨rfl, rfl⟩

/-- 第一百零六条第四项：行李是依旅客运输合同由承运人载运的物品或者车辆，活动物除外。 -/
@[legal_model]
def isLuggage (liveAnimal underPassengerContract : Bool) : Bool :=
  underPassengerContract && !liveAnimal

/-- 第一百零六条第四项：活动物不属行李，非活动物的合同载运物才属行李。 -/
theorem live_animals_excluded_from_luggage :
    isLuggage true true = false ∧ isLuggage false true = true := ⟨rfl, rfl⟩

/-- 第一百零七条：客票是合同成立的凭证，其功能是证据而非合同成立要件。 -/
@[legal_auxiliary "第一百零七条客票功能的两种解释载体，本身不作出法律判断"]
inductive TicketRole where
  | constitutive
  | evidence
  deriving DecidableEq, Repr

@[legal_model]
def ticketVoucherRole : TicketRole := .evidence

/-- 第一百零七条：本模型把客票登记为合同成立的凭证（证据），不是成立要件。 -/
theorem ticket_voucher_is_evidence_not_constitutive :
    ticketVoucherRole = .evidence := rfl

/-- 第一百零八条：四类无效条款。 -/
@[legal_auxiliary "第一百零八条四类无效条款的枚举载体，本身不作出法律判断"]
inductive VoidClauseKind where
  | excludedLiability
  | loweredLimit
  | reversedBurden
  | restrictedClaim
  deriving DecidableEq, Repr

@[legal_model]
def voidClauseKinds : List VoidClauseKind :=
  [.excludedLiability, .loweredLimit, .reversedBurden, .restrictedClaim]

/-- 第一百零八条第一款：无效条款恰好四类：免除法定责任、降低限额、反向举证、限制赔偿请求。 -/
theorem void_clause_kinds_are_four :
    voidClauseKinds.length = 4 := rfl

/-- 条款效力的一般筛选：真为有效，假为无效。 -/
@[legal_model]
def effectiveClauses (clauses : List Bool) : List Bool :=
  clauses.filter (fun b => b)

/-- 第一百零八条第二款：一项条款无效不影响其他条款的效力。 -/
theorem void_clause_is_severable :
    effectiveClauses [false, true, true] = [true, true] := rfl

/-! ## 二、运输期间（第一百零九条） -/

/-- 第一百零九条第一款：旅客运输期间自登船至离船；票价含接送费用的，含经水路接送时间，
但不含港站、码头或者其他港口设施内的时间。 -/
@[legal_model]
def carriagePeriod (aboard shuttleFareIncluded shuttleLeg inPortFacility : Bool) : Bool :=
  aboard || (shuttleFareIncluded && shuttleLeg && !inPortFacility)

/-- 第一百零九条第一款：旅客在船上时必在运输期间内。 -/
theorem aboard_is_in_carriage_period (fare leg facility : Bool) :
    carriagePeriod true fare leg facility = true := by
  simp [carriagePeriod]

/-- 第一百零九条第一款：港站、码头或者港口其他设施内的时间排除在旅客运输期间之外。 -/
theorem port_facility_time_excluded :
    carriagePeriod false true true true = false := rfl

/-- 第一百零九条第一款：接送航段只有在票价含接送费用时才计入运输期间。 -/
theorem shuttle_leg_requires_fare_inclusion :
    carriagePeriod false false true false = false ∧
      carriagePeriod false true true false = true := ⟨rfl, rfl⟩

/-- 第一百零九条第二款：自带行李由承运人或者其受雇人、代理人接收尚未交还时，
运输期间包括港站、码头或者港口其他设施内的时间。 -/
@[legal_model]
def selfCarriedFacilityTime (receivedByCarrier returnedToPassenger : Bool) : Bool :=
  receivedByCarrier && !returnedToPassenger

/-- 第一百零九条第二款：接收且未交还时港口设施时间计入，交还后不再计入。 -/
theorem self_carried_custody_extends_to_port :
    selfCarriedFacilityTime true false = true ∧
      selfCarriedFacilityTime true true = false := ⟨rfl, rfl⟩

/-- 第一百零九条第三款：自带行李以外的其他行李，运输期间自交付承运人或者其受雇人、
代理人时起至交还旅客时止。 -/
@[legal_model]
def checkedLuggagePeriod (delivered returned : Bool) : Bool :=
  delivered && !returned

/-- 第一百零九条第三款：托运行李的运输期间以交付为起点，未交付的时段在期间外。 -/
theorem checked_luggage_period_requires_delivery :
    checkedLuggagePeriod false false = false ∧
      checkedLuggagePeriod true false = true := ⟨rfl, rfl⟩

/-! ## 三、旅客义务与危险品（第一百一十与一百一十一条） -/

/-- 第一百一十条：无票、越级、超程或者不符合减价条件的优惠客票，均触发补足票款。 -/
@[legal_model]
def fareDeficitTrigger (noTicket overClass overDistance invalidDiscount : Bool) : Bool :=
  noTicket || overClass || overDistance || invalidDiscount

/-- 第一百一十条：四种票务瑕疵分别都触发补足票款。 -/
theorem any_fare_irregularity_triggers_supplement :
    fareDeficitTrigger true false false false = true ∧
      fareDeficitTrigger false true false false = true ∧
      fareDeficitTrigger false false true false = true ∧
      fareDeficitTrigger false false false true = true := ⟨rfl, rfl, rfl, rfl⟩

/-- 第一百一十条：旅客拒不支付票款时，船长有权在适当地点令其离船，承运人仍有权要求其支付。 -/
@[legal_model]
def captainMayDisembark (refusesPayment : Bool) : Bool := refusesPayment

@[legal_model]
def fareClaimAfterDisembark (refused : Bool) : Bool := refused

/-- 第一百一十条：令其离船以拒不支付为条件，且离船不消灭承运人的票款请求权。 -/
theorem disembark_requires_refusal_and_claim_survives :
    captainMayDisembark false = false ∧ captainMayDisembark true = true ∧
      fareClaimAfterDisembark true = true := ⟨rfl, rfl, rfl⟩

/-- 第一百一十一条第二款：对违禁品、危险品，承运人有权卸下、销毁、消除危险性或者送交有关部门。 -/
@[legal_model]
def carrierMayDisposeDangerous (dangerous : Bool) : Bool := dangerous

/-- 第一百一十一条第二款：只有违禁品、危险品才触发处置权。 -/
theorem dangerous_goods_disposable :
    carrierMayDisposeDangerous true = true ∧
      carrierMayDisposeDangerous false = false := ⟨rfl, rfl⟩

/-- 第一百一十一条第二款：承运人依本条处置不承担赔偿责任。 -/
@[legal_model]
def disposalLiability : Bool := false

/-- 第一百一十一条第三款：旅客违反第一款造成损害的，应当承担赔偿责任。 -/
@[legal_model]
def passengerDangerLiability (dangerous carriedOnboard : Bool) : Bool :=
  dangerous && carriedOnboard

/-- 第一百一十一条第二、三款：处置人免责，旅客对因其违规造成的损害负责。 -/
theorem disposal_without_liability_and_passenger_bears_damage :
    disposalLiability = false ∧ passengerDangerLiability true true = true ∧
      passengerDangerLiability true false = false := ⟨rfl, rfl, rfl⟩

/-! ## 四、承运人责任基础（第一百一十二至一百一十四条） -/

/-- 第一百一十二条第三款：引起承运人过错推定的六类事故原因。 -/
@[legal_auxiliary "第一百一十二条第三款六项事故原因的枚举载体，本身不作出法律判断"]
inductive AccidentCause where
  | sinking
  | collision
  | stranding
  | explosion
  | fire
  | shipDefect
  | other
  deriving DecidableEq, Repr

@[legal_model]
def presumedAccidents : List AccidentCause :=
  [.sinking, .collision, .stranding, .explosion, .fire, .shipDefect]

/-- 第一百一十二条第三款：六类事故原因封闭列举。 -/
theorem presumed_accident_categories_are_six :
    presumedAccidents.length = 6 := rfl

/-- 第一百一十二条第三、四款的四类赔偿项目。 -/
@[legal_auxiliary "第一百一十二条第三款与第四款赔偿项目的分类载体，本身不作出法律判断"]
inductive LossHead where
  | personalInjury
  | selfCarried
  | vehicle
  | otherLuggage
  deriving DecidableEq, Repr

/-- 第一百一十二条第三款对人身伤亡、自带行李、车辆所载行李只在六类事故下推定过错；
第四款对其他行李不论何种事故一律推定。 -/
@[legal_model]
def presumedFault (head : LossHead) (cause : AccidentCause) : Bool :=
  match head with
  | .otherLuggage => true
  | _ => decide (cause ≠ .other)

/-- 第一百一十二条第四款：其他行李的过错推定不问事故原因。 -/
theorem other_luggage_presumed_regardless_of_cause :
    presumedFault .otherLuggage .other = true := rfl

/-- 第一百一十二条第二款：推定以外，请求人对承运人或者其受雇人、代理人的过错负举证责任。 -/
@[legal_model]
def burdenOnClaimant (head : LossHead) (cause : AccidentCause) : Bool :=
  !presumedFault head cause

/-- 第一百一十二条第二款：推定外由请求人举证，推定内则不由请求人举证。 -/
theorem claimant_bears_burden_outside_presumption :
    burdenOnClaimant .personalInjury .other = true ∧
      burdenOnClaimant .personalInjury .fire = false := ⟨rfl, rfl⟩

/-- 第一百一十二条第三、四款：推定范围内承运人须提出相反证据才能免责；范围外以已证过错为准。 -/
@[legal_model]
def establishesFault (head : LossHead) (cause : AccidentCause)
    (provedFault rebutted : Bool) : Bool :=
  if presumedFault head cause then !rebutted else provedFault

/-- 第一百一十二条：推定使承运人无须证明过错即被认定过错，反驳则清除；范围外必须证明过错。 -/
theorem presumption_establishes_fault_and_rebuttal_clears :
    establishesFault .personalInjury .fire false false = true ∧
      establishesFault .personalInjury .fire false true = false ∧
      establishesFault .personalInjury .other false true = false ∧
      establishesFault .personalInjury .other true false = true := ⟨rfl, rfl, rfl, rfl⟩

/-- 第一百一十三条第一款：旅客本人过失或者与承运人共同过失，可以免除或者相应减轻承运人责任。 -/
@[legal_model]
def passengerFaultRelief (passengerFault : Bool) : Bool := passengerFault

/-- 第一百一十三条第一款：旅客过失范围内承运人责任可减免。 -/
theorem passenger_fault_reduces_liability :
    passengerFaultRelief false = false ∧ passengerFaultRelief true = true := ⟨rfl, rfl⟩

/-- 第一百一十三条第二款：旅客故意造成人身伤亡或者行李损失的，或者人身伤亡系旅客本人健康原因造成的，
承运人不承担赔偿责任。 -/
@[legal_model]
def exemptedByPassenger (intent personalInjury health : Bool) : Bool :=
  intent || (personalInjury && health)

/-- 第一百一十三条第二款：旅客故意对人身伤亡与行李损失均可免责，健康原因只就人身伤亡免责。 -/
theorem passenger_intent_or_health_excuse :
    exemptedByPassenger true false false = true ∧
      exemptedByPassenger false true true = true ∧
      exemptedByPassenger false false true = false := ⟨rfl, rfl, rfl⟩

/-- 第五章过错免责事由的枚举：旅客过失、旅客故意、健康原因。 -/
@[legal_auxiliary "第五章旅客过错免责事由的枚举载体，本身不作出法律判断"]
inductive PassengerExemption where
  | passengerFault
  | passengerIntent
  | passengerHealth
  deriving DecidableEq, Repr

@[legal_model]
def passengerExemptions : List PassengerExemption :=
  [.passengerFault, .passengerIntent, .passengerHealth]

/-- 第五章的免责事由只有该项列举，不含第四章第五十二条的航海过失免责。 -/
theorem no_nautical_fault_exemption_passenger_chapter :
    passengerExemptions.length = 3 ∧
      exemptIn false ExemptCause.nauticalFault = true := ⟨rfl, rfl⟩

/-- 第一百一十四条第一款：承运人对旅客的货币、金银、珠宝、有价证券或者其他贵重物品，不承担赔偿责任。 -/
@[legal_model]
def valuablesCarrierLiable (agreedCustody : Bool) : Bool := agreedCustody

/-- 第一百一十四条第二款：约定由承运人保管的，依第一百一十五条赔偿；书面约定高于法定限额的从约定。 -/
@[legal_model]
def valuablesCap (agreedCustody higherWrittenAgreed : Bool)
    (statutory agreedAmount : Nat) : Nat :=
  if !agreedCustody then 0
  else if higherWrittenAgreed then max statutory agreedAmount
  else statutory

/-- 第一百一十四条：无保管约定免责，有约定受法定限额约束，书面约定更高数额时取更高数额。 -/
theorem valuables_agreement_controls_cap :
    valuablesCap true true 180000 500000 = 500000 ∧
      valuablesCap true false 180000 500000 = 180000 ∧
      valuablesCap false true 180000 500000 = 0 := ⟨rfl, rfl, rfl⟩

/-! ## 五、赔偿限额与免赔额（第一百一十五条） -/

/-- 第一百一十五条第一款第一项：旅客人身伤亡，每名旅客 175000 计算单位。 -/
@[legal_model]
def personalInjuryLimit : Nat := 175000 * 100

/-- 第一百一十五条第一款第二项：旅客自带行李灭失或者损坏，每名旅客 1800 计算单位。 -/
@[legal_model]
def selfCarriedLuggageLimit : Nat := 1800 * 100

/-- 第一百一十五条第一款第三项：旅客车辆包括该车辆所载行李，每一车辆 10000 计算单位。 -/
@[legal_model]
def vehicleLuggageLimit : Nat := 10000 * 100

/-- 第一百一十五条第一款第四项：其他行李，每名旅客 2700 计算单位。 -/
@[legal_model]
def otherLuggageLimit : Nat := 2700 * 100

/-- 第一百一十五条第一款：四项限额以其百分之一计算单位的最小整数记。 -/
theorem passenger_limits_values :
    personalInjuryLimit = 17500000 ∧ selfCarriedLuggageLimit = 180000 ∧
      vehicleLuggageLimit = 1000000 ∧ otherLuggageLimit = 270000 := by decide

/-- 第一百一十五条第一款：四项限额严格递增：自带行李 < 其他行李 < 车辆 < 人身伤亡。 -/
theorem passenger_limits_strictly_ordered :
    selfCarriedLuggageLimit < otherLuggageLimit ∧
      otherLuggageLimit < vehicleLuggageLimit ∧
      vehicleLuggageLimit < personalInjuryLimit := by decide

/-- 第一百一十五条第二款：车辆损失免赔额不超过 300 计算单位，其他行李不超过 135 计算单位；
自带行李与人身伤亡无免赔额。 -/
@[legal_model]
def deductibleCap (head : LossHead) : Nat :=
  match head with
  | .vehicle => 300 * 100
  | .otherLuggage => 135 * 100
  | _ => 0

/-- 第一百一十五条第二款：车辆与其他行李的免赔额上限分别为 300 与 135 计算单位。 -/
theorem deductible_caps_are_300_and_135 :
    deductibleCap .vehicle = 30000 ∧ deductibleCap .otherLuggage = 13500 := ⟨rfl, rfl⟩

/-- 第一百一十五条第二款：自带行李与人身伤亡不存在约定免赔额。 -/
theorem self_carried_luggage_has_no_deductible :
    deductibleCap .selfCarried = 0 ∧ deductibleCap .personalInjury = 0 := ⟨rfl, rfl⟩

/-- 第一百一十五条第二款：约定免赔额不得超过该项上限。 -/
@[legal_model]
def deductibleAllowed (head : LossHead) (agreed : Nat) : Bool :=
  decide (agreed ≤ deductibleCap head)

/-- 第一百一十五条第二款：超过上限一单位即不允许，等于上限仍允许。 -/
theorem deductible_above_cap_invalid_below_valid :
    deductibleAllowed .vehicle 30001 = false ∧
      deductibleAllowed .vehicle 30000 = true ∧
      deductibleAllowed .otherLuggage 13501 = false ∧
      deductibleAllowed .otherLuggage 13500 = true := ⟨rfl, rfl, rfl, rfl⟩

/-- 第一百一十五条第二款：计算损失赔偿数额时应当扣除约定的承运人免赔额。 -/
@[legal_model]
def netOfDeductible (loss deductible : Nat) : Nat :=
  loss - min loss deductible

/-- 第一百一十五条第二款：扣除免赔额后的赔偿不超过损失本身。 -/
theorem deductible_never_increases_compensation (loss deductible : Nat) :
    netOfDeductible loss deductible ≤ loss :=
  Nat.sub_le loss (min loss deductible)

/-- 第一百一十五条第三款：书面约定高于法定限额的从约定；与第一百零八条第二项相配，约定只能上调不能下调。 -/
@[legal_model]
def writtenHigherLimit (statutory agreed : Nat) : Nat := max statutory agreed

/-- 第一百一十五条第三款与第一百零八条第二项：约定不得降低第一百一十五条第一款的限额。 -/
theorem written_agreement_never_lowers_limit (statutory agreed : Nat) :
    statutory ≤ writtenHigherLimit statutory agreed :=
  Nat.le_max_left statutory agreed

/-- 赔偿不超过责任限额，也不超过实际损失。 -/
@[legal_model]
def recoverWithinLimit (loss limit : Nat) : Nat := min loss limit

/-- 第一百一十五条：赔偿以限额与实际损失二者中较低者为上限。 -/
theorem recovery_within_limit (loss limit : Nat) :
    recoverWithinLimit loss limit ≤ limit ∧ recoverWithinLimit loss limit ≤ loss :=
  ⟨Nat.min_le_right loss limit, Nat.min_le_left loss limit⟩

/-- 第一百一十四条第二款转致第一百一十五条时，保管贵重物品适用哪一档限额未明示：
归入自带行李则适用 1800 计算单位的限额，归入其他行李则适用 2700 计算单位的限额。
该分岔属于 `interpretiveGap`，本模块不作立法缺陷处理。 -/
@[legal_model]
def valuablesCapUnderSelfCarried : Nat := selfCarriedLuggageLimit

@[legal_model]
def valuablesCapUnderOtherLuggage : Nat := otherLuggageLimit

/-- 第一百一十四条第二款与第一百一十五条的档位分岔：同一容器在两种归类下限额不同。 -/
theorem deposited_valuables_limit_category_gap :
    valuablesCapUnderSelfCarried ≠ valuablesCapUnderOtherLuggage := by decide

/-! ## 六、限额失权（第一百一十六条） -/

/-- 第一百一十六条：承运人或者其受雇人、代理人因故意或者明知可能造成损害而轻率地作为或者不作为，
不得援用第一百一十四条、第一百一十五条限制赔偿责任。 -/
@[legal_model]
def limitForfeited (intentionalOrReckless : Bool) : Bool := intentionalOrReckless

/-- 第一百一十六条：故意或者轻率行为使限额失权，一般过失不使限额失权。 -/
theorem intent_or_recklessness_forfeits_limit :
    limitForfeited true = true ∧ limitForfeited false = false := ⟨rfl, rfl⟩

/-- 第一百一十六条第一款针对承运人本人的故意或者轻率行为；第二款仅使有该行为的受雇人、
代理人失权，承运人的限额不因受雇人行为当然丧失。 -/
@[legal_model]
def carrierLimitAvailable (carrierMisconduct _servantMisconduct : Bool) : Bool :=
  !carrierMisconduct

@[legal_model]
def servantLimitAvailable (_carrierMisconduct servantMisconduct : Bool) : Bool :=
  !servantMisconduct

/-- 第一百一十六条：各自主体的限额只因自身的故意或者轻率行为丧失。 -/
theorem each_party_forfeits_only_by_own_conduct :
    carrierLimitAvailable true false = false ∧
      carrierLimitAvailable false true = true ∧
      servantLimitAvailable false true = false ∧
      servantLimitAvailable true false = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 七、行李损坏通知（第一百一十七条） -/

/-- 第一百一十七条第二款：不明显损坏与灭失的通知期间为离船、交还或者应当交还之日起
十五日内，采次日起算、含第十五日的闭区间口径。 -/
@[legal_model]
def inNoticeWindow (start day : Nat) : Bool :=
  decide (start < day ∧ day ≤ start + 15)

/-- 第一百一十七条第二款：第十五日为期间最后一日，第十六日已逾期。 -/
theorem fifteenth_day_timely_and_sixteenth_late :
    inNoticeWindow 0 15 = true ∧ inNoticeWindow 0 16 = false := by decide

/-- 第一百一十七条第四款：已经联合检查或者检验的，无需提交书面通知。 -/
@[legal_model]
def writtenNoticeRequired (jointInspection : Bool) : Bool :=
  !jointInspection

/-- 第一百一十七条第四款：联合检查时免除书面通知，未联合检查时仍须通知。 -/
theorem joint_inspection_waives_written_notice :
    writtenNoticeRequired true = false ∧ writtenNoticeRequired false = true := ⟨rfl, rfl⟩

/-- 第一百一十七条第三款：未及时提交书面通知，除非提出相反证据，视为完整无损收到行李。 -/
@[legal_model]
def deemedIntact (noticeMissing noContraryEvidence : Bool) : Bool :=
  noticeMissing && noContraryEvidence

/-- 第一百一十七条第三款：逾期未通知且无相反证据时视为完好；有相反证据时不得视为完好。 -/
theorem late_notice_deems_intact_unless_contrary_evidence :
    deemedIntact true true = true ∧ deemedIntact true false = false := ⟨rfl, rfl⟩

/-! ## 八、责任主体与连带（第一百一十八至一百二十四条） -/

/-- 第一百一十八条：赔偿请求的基础分为合同或者侵权。 -/
@[legal_auxiliary "第一百一十八条请求基础的枚举载体，本身不作出法律判断"]
inductive ClaimBasis where
  | contractual
  | tort
  deriving DecidableEq, Repr

/-- 第一百一十八条第一款：无论请求人是否为合同一方、也无论依合同或者侵权提出请求，
均适用本章的抗辩与限额。第二款对受雇人、代理人附带「行为在受雇或者受委托范围内」的条件。 -/
@[legal_model]
def chapterDefenceApplies (_claimantIsParty : Bool) (_basis : ClaimBasis)
    (servant : Bool) (withinScope : Bool) : Bool :=
  if servant then withinScope else true

/-- 第一百一十八条第一款：对承运人本人的请求不因请求人身份与请求权基础而不同。 -/
theorem defence_ignores_claimant_and_basis (basis₁ basis₂ : ClaimBasis)
    (servant withinScope : Bool) :
    chapterDefenceApplies true basis₁ servant withinScope =
      chapterDefenceApplies false basis₂ servant withinScope := by
  cases servant <;> cases withinScope <;> rfl

/-- 第一百一十八条第二款：受雇人、代理人在受雇或者受委托范围内享有抗辩，范围外不享有。 -/
theorem servant_defence_follows_scope :
    chapterDefenceApplies false .tort true true = true ∧
      chapterDefenceApplies false .tort true false = false ∧
      chapterDefenceApplies false .tort false false = true := ⟨rfl, rfl, rfl⟩

/-- 第一百一十九条：承运人委托实际承运人不减轻其对全部运输的责任。 -/
@[legal_model]
def carrierRemainsLiable (_delegated : Bool) : Bool := true

/-- 第一百一十九条：委托与否不影响承运人对全程运输负责。 -/
theorem delegation_does_not_reduce_carrier_liability :
    carrierRemainsLiable true = carrierRemainsLiable false := rfl

/-- 第一百一十九条：承运人对实际承运人及其受雇人、代理人在受雇或者受委托范围内的行为负责。 -/
@[legal_model]
def carrierLiableForActualCarrier (actualFault : Bool) : Bool := actualFault

/-- 第一百一十九条：实际承运人有过错时承运人负责。 -/
theorem carrier_answers_for_actual_carrier_fault :
    carrierLiableForActualCarrier true = true ∧
      carrierLiableForActualCarrier false = false := ⟨rfl, rfl⟩

/-- 第一百二十条：本章关于承运人责任的规定适用于实际承运人，关于承运人的受雇人、
代理人责任的规定适用于实际承运人的受雇人、代理人。 -/
@[legal_model]
def chapterBindsActualCarrier : Bool := true

@[legal_model]
def chapterBindsActualCarrierServants : Bool := true

/-- 第一百二十条：实际承运人及其受雇人、代理人受本章责任规定约束。 -/
theorem chapter_binds_actual_carrier_and_servants :
    chapterBindsActualCarrier = true ∧ chapterBindsActualCarrierServants = true := ⟨rfl, rfl⟩

/-- 第一百二十一条：承运人承担本章未规定的义务或者放弃本章赋予的权利的特别协议，
经实际承运人书面明确同意的对实际承运人发生效力；其是否同意不影响协议对承运人的效力。 -/
@[legal_model]
def specialAgreementBindsActual (actualWrittenConsent : Bool) : Bool :=
  actualWrittenConsent

@[legal_model]
def specialAgreementBindsCarrier (_actualConsent : Bool) : Bool := true

/-- 第一百二十一条：特别协议对实际承运人以书面明确同意为条件，对承运人始终有效。 -/
theorem special_agreement_consent_split :
    specialAgreementBindsActual false = false ∧
      specialAgreementBindsActual true = true ∧
      specialAgreementBindsCarrier false = true ∧
      specialAgreementBindsCarrier true = true := ⟨rfl, rfl, rfl, rfl⟩

/-- 第一百二十二条：承运人与实际承运人均负有赔偿责任的，在责任范围内承担连带责任。 -/
@[legal_model]
def jointLiability (carrierLiable actualLiable : Bool) : Bool :=
  carrierLiable && actualLiable

/-- 第一百二十二条：连带责任以双方均负责任为条件，且双方地位对称。 -/
theorem joint_liability_requires_both_and_is_symmetric (c a : Bool) :
    (jointLiability c a = true ↔ c = true ∧ a = true) ∧
      jointLiability c a = jointLiability a c := by
  constructor
  · simp [jointLiability]
  · cases c <;> cases a <;> rfl

/-- 第一百二十三条：分别向承运人、实际承运人及其受雇人、代理人提出赔偿请求的，
赔偿总额不得超过第一百一十五条规定的限额。 -/
@[legal_model]
def aggregateRecovery (claims : List Nat) : Nat := claims.sum

@[legal_model]
def aggregateCap (claims : List Nat) (cap : Nat) : Nat :=
  min claims.sum cap

/-- 第一百二十三条：对全部责任主体的请求总额以第一百一十五条限额封顶，同时不超过请求总额。 -/
theorem aggregate_cap_bounds_total (claims : List Nat) (cap : Nat) :
    aggregateCap claims cap ≤ cap ∧ aggregateCap claims cap ≤ claims.sum :=
  ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- 第一百二十四条：第一百一十九条至第一百二十三条的规定不影响承运人和实际承运人之间相互追偿。 -/
@[legal_model]
def recourseAvailable (_externalLiability : Bool) : Bool := true

/-- 第一百二十四条：对外责任的范围不改变内部相互追偿权。 -/
theorem mutual_recourse_preserved :
    recourseAvailable false = true ∧ recourseAvailable true = true := ⟨rfl, rfl⟩

/-! ## 九、保险与财务保证（第一百二十五至一百二十六条） -/

/-- 第一百二十五条：承运人或者实际承运人应当就旅客人身伤亡赔偿责任进行责任保险或者取得相应的财务保证。 -/
@[legal_model]
def insuranceOrGuarantee (insurance guarantee : Bool) : Bool :=
  insurance || guarantee

/-- 第一百二十五条：责任保险或者财务保证两者择一即可，两者皆无为不履行。 -/
theorem insurance_or_guarantee_required :
    insuranceOrGuarantee true true = true ∧ insuranceOrGuarantee true false = true ∧
      insuranceOrGuarantee false true = true ∧ insuranceOrGuarantee false false = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 第一百二十六条第一款：旅客人身伤亡损害赔偿请求可以直接向责任保险人或者财务保证人提出；
承运人或者实际承运人丧失限额不影响保险人或者财务保证人援用限额。 -/
@[legal_model]
def directClaimAgainstInsurer : Bool := true

@[legal_model]
def insurerLimitSurvivesCarrierForfeiture (_carrierForfeited : Bool) : Bool := true

/-- 第一百二十六条第一款：旅客享有直接请求权，且承运人失权不连带剥夺保险人的限额利益。 -/
theorem direct_claim_and_insurer_limit_survive :
    directClaimAgainstInsurer = true ∧ insurerLimitSurvivesCarrierForfeiture true = true ∧
      insurerLimitSurvivesCarrierForfeiture false = true := ⟨rfl, rfl, rfl⟩

/-- 第一百二十六条第二款：保险人可以以损害是承运人或者实际承运人的故意造成的进行抗辩，
并可以援用承运人或者实际承运人除破产或者清算之外的理由进行抗辩。 -/
@[legal_auxiliary "第一百二十六条第二款保险人抗辩事由的枚举载体，本身不作出法律判断"]
inductive InsurerDefenceReason where
  | carrierIntent
  | bankruptcy
  | liquidation
  | otherCarrierDefence
  deriving DecidableEq, Repr

@[legal_model]
def insurerMayInvoke (reason : InsurerDefenceReason) : Bool :=
  match reason with
  | .bankruptcy | .liquidation => false
  | _ => true

/-- 第一百二十六条第二款：故意抗辩与其他理由可用，破产、清算两项不得援用。 -/
theorem insurer_defences_bifurcation :
    insurerMayInvoke .carrierIntent = true ∧ insurerMayInvoke .bankruptcy = false ∧
      insurerMayInvoke .liquidation = false ∧ insurerMayInvoke .otherCarrierDefence = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第105条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText105 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 105, "1"⟩
  quotation := "海上旅客运输合同，是指承运人以客轮、邮轮等适合的船舶经海路运输旅客及其行李，由旅客支付票款的合同。"

/-- 第106条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText106 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 106, "1"⟩
  quotation := "本章下列用语的含义：\n（一）承运人，是指本人或者委托他人以本人名义与旅客订立海上旅客运输合同的人。\n（二）实际承运人，是指接受承运人委托或者转委托，从事旅客及其行李全部运输或者部分运输的人。\n（三）旅客，是指根据海上旅客运输合同运输的人；经承运人同意，根据海上货物运输合同，随船护送货物的人，视为旅客。\n（四）行李，是指根据海上旅客运输合同由承运人载运的任何物品或者车辆，但是活动物除外。\n（五）自带行李，是指旅客自行携带、保管或者放置在客舱中的行李。"

/-- 第107条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText107 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 107, "1"⟩
  quotation := "旅客客票是海上旅客运输合同成立的凭证。"

/-- 第108条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText108 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 108, "2"⟩
  quotation := "海上旅客运输合同中含有下列内容之一的条款无效：\n（一）免除承运人对旅客应当承担的法定责任；\n（二）降低本章规定的承运人责任限额；\n（三）对本章规定的举证责任作出相反的约定；\n（四）限制旅客提出赔偿请求的权利。\n前款规定的合同条款的无效，不影响合同其他条款的效力。"

/-- 第109条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText109 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 109, "3"⟩
  quotation := "海上旅客运输的运输期间，自旅客登船时起至旅客离船时止。客票票价含接送费用的，运输期间包括承运人经水路将旅客从岸上接到船上和从船上送到岸上的时间，但是不包括旅客在港站内、码头上或者在港口其他设施内的时间。\n旅客自带行李的运输期间适用前款规定。旅客自带行李由承运人或者其受雇人、代理人接收尚未交还给旅客的，运输期间包括旅客在港站内、码头上或者在港口其他设施内的时间。\n旅客自带行李以外的其他行李，运输期间自旅客将行李交付承运人或者承运人的受雇人、代理人时起至承运人或者承运人的受雇人、代理人交还旅客时止。"

/-- 第110条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText110 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 110, "1"⟩
  quotation := "旅客无票乘船、越级乘船、超程乘船或者持不符合减价条件的优惠客票乘船的，应当按照规定补足票款，承运人可以按照规定加收票款；拒不支付票款的，船长有权在适当地点令其离船，承运人有权要求其支付。"

/-- 第111条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText111 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 111, "3"⟩
  quotation := "旅客不得随身携带或者在行李中夹带违禁品或者易燃、易爆、有毒、有腐蚀性、有放射性以及其他有可能危及船上人身和财产安全的危险品。\n承运人有权将旅客随身携带或者在行李中夹带的违禁品、危险品卸下、销毁或者消除危险性，或者送交有关部门，而不承担赔偿责任。\n旅客违反本条第一款规定，造成损害的，应当承担赔偿责任。"

/-- 第112条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText112 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 112, "4"⟩
  quotation := "在本法第一百零九条规定的旅客及其行李的运输期间，因承运人或者承运人的受雇人、代理人在受雇或者受委托的范围内的过错引起事故，造成旅客人身伤亡或者行李灭失、损坏的，承运人应当承担赔偿责任。\n请求人对承运人或者承运人的受雇人、代理人的过错，应当承担举证责任；但是，本条第三款、第四款规定的情形除外。\n旅客的人身伤亡或者自带行李、旅客车辆所载行李的灭失、损坏，是因船舶的沉没、碰撞、搁浅、爆炸、火灾或者船舶的缺陷引起的，承运人或者承运人的受雇人、代理人除非提出相反证据，应当视为其有过错。\n旅客自带行李、旅客车辆所载行李以外的其他行李的灭失或者损坏，无论因何种事故引起，承运人或者承运人的受雇人、代理人除非提出相反证据，应当视为其有过错。"

/-- 第113条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText113 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 113, "2"⟩
  quotation := "经承运人证明，旅客的人身伤亡或者行李的灭失、损坏是因旅客本人的过失或者旅客和承运人的共同过失造成的，可以免除或者相应减轻承运人的赔偿责任。\n经承运人证明，旅客的人身伤亡或者行李的灭失、损坏是因旅客本人的故意造成的，或者旅客的人身伤亡是旅客本人健康原因造成的，承运人不承担赔偿责任。"

/-- 第114条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText114 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 114, "2"⟩
  quotation := "承运人对旅客的货币、金银、珠宝、有价证券或者其他贵重物品所发生的灭失、损坏，不承担赔偿责任。\n旅客与承运人约定将前款规定的物品交由承运人保管的，承运人应当依据本法第一百一十五条的规定承担赔偿责任；双方书面约定的赔偿数额高于本法第一百一十五条规定的赔偿责任限额的，承运人应当按照约定的数额承担赔偿责任。"

/-- 第115条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 115, "3"⟩
  quotation := "承运人在每次海上旅客运输中的赔偿责任限额，按照下列规定执行：\n（一）旅客人身伤亡的，每名旅客不超过175000计算单位；\n（二）旅客自带行李灭失或者损坏的，每名旅客不超过1800计算单位；\n（三）旅客车辆包括该车辆所载行李灭失或者损坏的，每一车辆不超过10000计算单位；\n（四）本款第二项、第三项以外的旅客其他行李灭失或者损坏的，每名旅客不超过2700计算单位。\n承运人和旅客可以约定承运人对旅客车辆和旅客车辆以外的其他行李损失的免赔额。但是，对每一车辆损失的免赔额不得超过300计算单位，对每名旅客的车辆以外的其他行李损失的免赔额不得超过135计算单位。在计算每一车辆或者每名旅客的车辆以外的其他行李的损失赔偿数额时，应当扣除约定的承运人免赔额。\n承运人和旅客可以书面约定高于本条第一款规定的赔偿责任限额。"

/-- 第116条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText116 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 116, "2"⟩
  quotation := "经证明，旅客的人身伤亡或者行李的灭失、损坏是因承运人的故意或者明知可能造成损害而轻率地作为或者不作为造成的，承运人不得援用本法第一百一十四条和第一百一十五条限制赔偿责任的规定。\n经证明，旅客的人身伤亡或者行李的灭失、损坏是因承运人的受雇人、代理人的故意或者明知可能造成损害而轻率地作为或者不作为造成的，承运人的受雇人、代理人不得援用本法第一百一十四条和第一百一十五条限制赔偿责任的规定。"

/-- 第117条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText117 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 117, "5"⟩
  quotation := "行李发生明显损坏的，旅客应当按照下列规定向承运人或者承运人的受雇人、代理人提交书面通知：\n（一）自带行李、旅客车辆所载行李，应当在旅客离船前或者离船时提交；\n（二）其他行李，应当在行李交还前或者交还时提交。\n行李的损坏不明显，旅客在离船时或者行李交还时难以发现的，以及行李发生灭失的，旅客应当在离船或者行李交还或者应当交还之日起十五日内，向承运人或者承运人的受雇人、代理人提交书面通知。\n旅客未依据本条第一款、第二款规定及时提交书面通知的，除非提出相反证据，视为已经完整无损地收到行李。\n行李交还时，旅客已经与承运人对行李进行联合检查或者检验的，无需提交书面通知。"

/-- 第118条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText118 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 118, "2"⟩
  quotation := "就旅客人身伤亡或者行李灭失、损坏通过诉讼、仲裁等方式对承运人提起的任何赔偿请求，无论请求人是否为合同的一方，也无论是根据合同或者侵权行为提出请求，均适用本章关于承运人的抗辩理由和限制赔偿责任的规定。\n对承运人的受雇人、代理人提起前款赔偿请求的，承运人的受雇人或者代理人证明其行为在受雇或者受委托的范围内的，适用前款规定。"

/-- 第119条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText119 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 119, "1"⟩
  quotation := "承运人将旅客及其行李全部运输或者部分运输委托给实际承运人履行的，仍然应当依照本章规定，对全部运输负责。实际承运人履行运输的，承运人应当对实际承运人的行为或者实际承运人的受雇人、代理人在受雇或者受委托的范围内的行为负责。"

/-- 第120条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText120 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 120, "1"⟩
  quotation := "本章关于承运人责任的规定，适用于实际承运人。本章关于承运人的受雇人、代理人责任的规定，适用于实际承运人的受雇人、代理人。"

/-- 第121条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText121 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 121, "1"⟩
  quotation := "承运人承担本章未规定的义务或者放弃本章赋予的权利的任何特别协议，经实际承运人书面明确同意的，对实际承运人发生效力；实际承运人是否同意，不影响此项特别协议对承运人的效力。"

/-- 第122条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText122 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 122, "1"⟩
  quotation := "承运人与实际承运人均负有赔偿责任的，应当在此项责任范围内承担连带责任。"

/-- 第123条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText123 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 123, "1"⟩
  quotation := "就旅客的人身伤亡或者行李的灭失、损坏，分别向承运人、实际承运人以及他们的受雇人、代理人提出赔偿请求的，赔偿总额不得超过本法第一百一十五条规定的限额。"

/-- 第124条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText124 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 124, "1"⟩
  quotation := "本法第一百一十九条至第一百二十三条的规定，不影响承运人和实际承运人之间相互追偿。"

/-- 第125条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText125 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 125, "1"⟩
  quotation := "承运人或者实际承运人应当对旅客人身伤亡赔偿责任进行责任保险或者取得相应的财务保证。"

/-- 第126条原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText126 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 126, "2"⟩
  quotation := "旅客人身伤亡损害赔偿请求可以直接向责任保险人或者财务保证人提出。承运人或者实际承运人丧失本章规定的限制赔偿责任权利的，不影响其责任保险人或者财务保证人援用本章规定限制赔偿责任。\n责任保险人或者财务保证人有权以损害是因承运人或者实际承运人的故意造成的进行抗辩，并有权援用承运人或者实际承运人除破产或者清算之外的理由进行抗辩。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (passengerContractOk,
   isPassenger,
   isLuggage,
   ticketVoucherRole,
   voidClauseKinds,
   effectiveClauses,
   carriagePeriod,
   selfCarriedFacilityTime,
   checkedLuggagePeriod,
   fareDeficitTrigger,
   captainMayDisembark,
   fareClaimAfterDisembark,
   carrierMayDisposeDangerous,
   disposalLiability,
   passengerDangerLiability,
   presumedAccidents,
   presumedFault,
   burdenOnClaimant,
   establishesFault,
   passengerFaultRelief,
   exemptedByPassenger,
   passengerExemptions,
   valuablesCarrierLiable,
   valuablesCap,
   personalInjuryLimit,
   selfCarriedLuggageLimit,
   vehicleLuggageLimit,
   otherLuggageLimit,
   deductibleCap,
   deductibleAllowed,
   netOfDeductible,
   writtenHigherLimit,
   recoverWithinLimit,
   valuablesCapUnderSelfCarried,
   valuablesCapUnderOtherLuggage,
   limitForfeited,
   carrierLimitAvailable,
   servantLimitAvailable,
   inNoticeWindow,
   writtenNoticeRequired,
   deemedIntact,
   chapterDefenceApplies,
   carrierRemainsLiable,
   carrierLiableForActualCarrier,
   chapterBindsActualCarrier,
   chapterBindsActualCarrierServants,
   specialAgreementBindsActual,
   specialAgreementBindsCarrier,
   jointLiability,
   aggregateRecovery,
   aggregateCap,
   recourseAvailable,
   insuranceOrGuarantee,
   directClaimAgainstInsurer,
   insurerLimitSurvivesCarrierForfeiture,
   insurerMayInvoke)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第五章海上旅客运输合同（第一百零五至一百二十六条）：过错责任与两类过错推定、无航海过失免责、四项旅客赔偿限额与免赔额、限额失权、行李通知、责任主体、连带与责任保险"
      scopeNote := "覆盖第一百零五至一百二十六条；计算单位换算基准日见 MaritimeCore 与第三百零六条，船舶物权与优先权见 MaritimeShipSecurity，货物运输见 MaritimeCargoCarriage 与 MaritimeCargoDocuments。行为标准、事故原因与过错程度属外部事实"
      supporting :=
        [        ⟨statuteText105, .relatedProvision, "第一百零五条提供海上旅客运输合同的定义与三项内容"⟩,
        ⟨statuteText106, .relatedProvision, "第一百零六条提供承运人、实际承运人、旅客、行李、自带行李的用语含义"⟩,
        ⟨statuteText107, .relatedProvision, "第一百零七条提供客票为合同成立凭证的定性"⟩,
        ⟨statuteText108, .relatedProvision, "第一百零八条提供四类无效条款与无效条款的可分性"⟩,
        ⟨statuteText109, .relatedProvision, "第一百零九条提供旅客、自带行李与其他行李的运输期间规则"⟩,
        ⟨statuteText110, .relatedProvision, "第一百一十条提供四种票务瑕疵的补票、加收与离船后果"⟩,
        ⟨statuteText111, .relatedProvision, "第一百一十一条提供违禁品、危险品的携带禁止、承运人处置权与旅客责任"⟩,
        ⟨statuteText112, .relatedProvision, "第一百一十二条提供过错责任、举证责任与两类过错推定"⟩,
        ⟨statuteText113, .relatedProvision, "第一百一十三条提供旅客过失的减免与故意、健康原因的免责"⟩,
        ⟨statuteText114, .relatedProvision, "第一百一十四条提供贵重物品的免责与约定保管后的赔偿规则"⟩,
        ⟨statuteText116, .relatedProvision, "第一百一十六条提供故意或者轻率行为导致的限额失权"⟩,
        ⟨statuteText117, .relatedProvision, "第一百一十七条提供行李损坏的书面通知期间、视为完好与联合检查例外"⟩,
        ⟨statuteText118, .relatedProvision, "第一百一十八条提供抗辩与限额对合同方/非合同方、合同/侵权请求的普适性"⟩,
        ⟨statuteText119, .relatedProvision, "第一百一十九条提供承运人对委托运输全程负责与对实际承运人行为负责"⟩,
        ⟨statuteText120, .relatedProvision, "第一百二十条提供本章承运人责任规定对实际承运人及其受雇人、代理人的适用"⟩,
        ⟨statuteText121, .relatedProvision, "第一百二十一条提供特别协议对实际承运人的书面同意要件与对承运人的效力"⟩,
        ⟨statuteText122, .relatedProvision, "第一百二十二条提供承运人与实际承运人的连带责任"⟩,
        ⟨statuteText123, .relatedProvision, "第一百二十三条提供分别请求时的赔偿总额封顶"⟩,
        ⟨statuteText124, .relatedProvision, "第一百二十四条提供承运人与实际承运人之间相互追偿不受影响"⟩,
        ⟨statuteText125, .relatedProvision, "第一百二十五条提供旅客人身伤亡赔偿的责任保险或者财务保证"⟩,
        ⟨statuteText126, .relatedProvision, "第一百二十六条提供对保险人、财务保证人的直接请求权与保险人的抗辩、限额"⟩]
      assumptions := ["赔偿限额以 0.01 计算单位（百分之一 SDR）为单位的自然数记录", "期间以自然数日记录，起算日为事件日，采次日起连续十五日的闭区间口径", "故意、轻率、受雇或者受委托的范围、书面同意与相反证据的认定属外部事实", "计算单位对人民币的换算不在本模块，复用 MaritimeCore.sdrToRmbFen", "第123条的总额封顶以第115条各项限额为参数，不重复展开第115条"]
      externalFacts := ["船舶是否适合、是否经海路运输、票款是否支付", "旅客、实际承运人身份与承运人同意的事实", "事故原因是否属于沉没、碰撞、搁浅、爆炸、火灾、船舶缺陷", "承运人、其受雇人、代理人是否故意或者明知可能造成损害而轻率作为或者不作为", "行李损坏是否明显、是否联合检查、通知是否提交及是否有相反证据", "承运人、实际承运人是否投保或者取得财务保证", "保险人或者财务保证人援引的具体抗辩理由"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage
