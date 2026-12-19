import CnLaw.Generated.ValidityEvents
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）》全 12 条核验

正式法名：《最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）》
文号：法释〔2026〕9 号（2025 年 12 月 23 日最高人民法院审判委员会第 1963 次会议通过，
2026 年 5 月 6 日公布，自 2026 年 6 月 30 日起施行）。
官方来源：`corpus/traffic_accident_interp2.md`（https://www.court.gov.cn/zixun/xiangqing/499051.html）。

## 与既有模块的分工
- `TrafficCompensationOrder.lean` 核验《民法典》第 1213 条三层赔偿顺位与第 1217 条好意同乘基础规则；
- `PersonalInjuryDamages.lean` 核验《人身损害赔偿解释》第 12、14、15、17 条单人年限与基数，并明示未建模
  第 17 条第 2 款多被扶养人份额分担与年赔偿总额上限；
- 本模块完整形式化《道交解释（二）》第 1–12 条，补齐上述空白并对接最高法 2026 年 5 月 6 日配套发布的
  6 件典型案例（https://www.court.gov.cn/zixun/xiangqing/499041.html）进行脱敏回放核验。

## 阅读导航与共用口径
1. 版本家族与第 12 条第 1 款整法施行效力锚点；
2. 第 1 条：租赁/借用多主体赔偿总受偿封顶与所有人、管理人超额追偿；
3. 第 2 条：“开门杀”乘车人责任纳入《民法典》第 1213 条赔偿顺位、禁止身份抗辩与仅故意可追偿；
4. 第 3 条：“好意同乘”无偿搭乘减责边界与第 2 款事故认定书防假阳性护栏；
5. 第 4 条：驾驶证超过有效期但尚未注销期间保险责任；
6. 第 5 条：工程专项作业机动车“通行/作业 × 道路内/道路外”四象限赔付矩阵与特种车三者险兜底；
7. 第 6–7 条：超龄劳动者误工费、诉中因他因死亡仍按定型化计算残疾赔偿金；
8. 第 8 条：多被扶养人生活费“先乘伤残系数再相加再封顶”精确算术、旧实务歧义口径对照与跨年不同年限边界；
9. 第 9–11 条：败诉受理费分担、三类公共基金防重复求偿与追偿合并审理、非机动车商业三者险合并审理与顺位；
10. 第 12 条第 2 款：2026-06-30 施行后的未终审适用与已终审再审不适用边界。

- 金额统一采用非负整数“分”（`Nat`），伤残丧失劳动能力程度以 `0..100` 百分比分子表示，零浮点近似；
- 省级上一年度城镇居民人均消费支出、交强险分项限额及商业险保额均作为显式输入参数，不硬编码统计或监管数字；
- 过错比例、好意同乘具体减责比例、商业险免责条款提示说明效力及个案事实认定均留作外部核定输入。
-/

namespace CnLaw.Semantics.CivilCommercial.Tort.TrafficAccidentInterp2

open CnLaw CnLaw.Organization CnLaw.Generated.ValidityEvents

/-! ## 0. 三值逻辑与精确算术辅助引理 -/

@[legal_auxiliary "纯三值逻辑否定等价辅助，不构成独立法律判断"]
private theorem factNot_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "纯自然数列表累加辅助，用于精确有理数通分和金额求和"]
private def sumNat (xs : List Nat) : Nat :=
  xs.foldl (· + ·) 0

@[legal_auxiliary "纯自然数列表累加上界引理，不构成独立法律判断"]
private theorem sumNat_cons (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := by
  have h : ∀ (acc : Nat) (ys : List Nat), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + y), ih y]
      omega
  unfold sumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact h x xs

@[legal_auxiliary "纯自然数列表乘法分配辅助，用于精确通分比较"]
private theorem sumNat_map_mul (k : Nat) (xs : List Nat) :
    sumNat (xs.map (· * k)) = sumNat xs * k := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat_cons, ih]
    rw [Nat.add_mul]

@[legal_auxiliary "纯自然数比较缩放引理，用于证明先乘伤残系数再封顶恒不低于先封顶再乘系数"]
private theorem min_mul_le_mul_min (s c d cap : Nat) (hd : d ≤ cap) :
    min s c * d ≤ min (s * d) (c * cap) := by
  by_cases hsc : s ≤ c
  · have h1 : min s c = s := Nat.min_eq_left hsc
    rw [h1]
    have h2 : s * d ≤ c * cap := Nat.mul_le_mul hsc hd
    exact Nat.le_min.mpr ⟨Nat.le_refl _, h2⟩
  · have hcs : c ≤ s := Nat.le_of_not_ge hsc
    have h1 : min s c = c := Nat.min_eq_right hcs
    rw [h1]
    have h2 : c * d ≤ s * d := Nat.mul_le_mul_right d hcs
    have h3 : c * d ≤ c * cap := Nat.mul_le_mul_left c hd
    exact Nat.le_min.mpr ⟨h2, h3⟩

/-! ## 1. 版本家族与第 12 条第 1 款施行效力 -/

/-- 《道交解释（二）》已登记的制定版（2025-12-23 通过，2026-06-30 施行）。 -/
inductive Edition where
  | enacted2025
  deriving DecidableEq, Repr

@[legal_auxiliary "仓库 manifest 锁定的官方全文摘要与施行起点，个案适用另按第12条第2款核验"]
def pinnedVersion : CnLaw.Edition.Version :=
  ⟨"traffic_accident_interp2", "traffic_accident_interp2",
   "5e693cd99ec3688b851c5ff0b175fe66437e2a9f3d847a519e9951eaf9fa984a",
   20260630, none⟩

@[legal_edition_family]
def family : CnLaw.Edition.Family Edition :=
  { instrument := edition_traffic_accident_interp2_2025_12_23.instrument
    registered := [(.enacted2025,
      ⟨edition_traffic_accident_interp2_2025_12_23,
       "最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [(.enacted2025, ⟨edition_traffic_accident_interp2_2025_12_23, pinnedVersion⟩)] }

/-- 第 12 条第 1 款整法施行锚点，直接绑定固定版本登记对象。 -/
@[legal_model, legal_validity_event]
def commencement : LegalModel CnLaw.TemporalValidity.Directive :=
  LegalModel.validity
    { source := review_traffic_accident_interp2_2025_12_23_12_1.source
      methods := [.literal]
      conclusion := "第12条第1款明确本解释自2026年6月30日起施行。"
      scopeNote := "仅表征整件司法解释文本效力起点；个案审级与再审衔接另按第12条第2款判断。" }
    review_traffic_accident_interp2_2025_12_23_12_1 rfl

theorem art12p1_text_window_boundary :
    commencement.expected = ⟨[⟨.corpus "traffic_accident_interp2", 20260630, .commencement⟩]⟩ ∧
    family.textAt [.enacted2025] 20260629 = .outsideRecordedPeriods ∧
    family.textAt [.enacted2025] 20260630 = .unique pinnedVersion := by
  decide

/-! ## 2. 第 1 条：租赁、借用机动车多主体赔偿封顶与超额追偿 -/

/-- 第 1 条租赁、借用情形下多主体责任输入。
金额单位统一为分；`ownerFaultShare` 为经法院核定的所有人或管理人过错责任数额。 -/
@[legal_model] structure LeaseBorrowLiabilityInput where
  totalLoss : Nat
  ownerAtFault : Bool
  ownerFaultShare : Nat
  ownerPrepaid : Nat
  deriving DecidableEq, Repr

/-- 第 1 条核算结果：使用人责任上限、所有人/管理人与使用人共同承担范围、
总受偿封顶，以及所有人/管理人先行支付超额部分向使用人的追偿额。 -/
@[legal_model] structure LeaseBorrowLiabilityResult where
  userTotalLiability : Nat
  ownerJointCap : Nat
  combinedPaymentCap : Nat
  ownerRecourseAgainstUser : Nat
  deriving DecidableEq, Repr

/-- 第 1 条规则：在租赁、借用等所有人/管理人与使用人分离情形下，
使用人承担全部侵权责任；所有人/管理人有过错的在其过错范围内共同承担（以总损失为限）；
双主体实际支付总和不超过总损失；所有人/管理人先行支付超过自身责任部分可向使用人追偿。 -/
@[legal_model] def leaseBorrowLiability :
    LegalModel (LeaseBorrowLiabilityInput → Option LeaseBorrowLiabilityResult) :=
  ⟨{ source := family.source .enacted2025 1 "1"
       "因租赁、借用等情形机动车所有人、管理人与使用人不是同一人时，发生交通事故造成他人损害，对于该机动车一方责任，被侵权人一并请求机动车使用人与机动车所有人、管理人承担的，由机动车使用人承担侵权人应承担的全部责任；机动车所有人、管理人对损害的发生有过错的，在其过错范围内与机动车使用人共同承担赔偿责任，但是责任主体实际支付的赔偿费用总和不应超出被侵权人应受偿的损失数额。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 1 "2"
          "机动车所有人、管理人先行支付赔偿费用后，就超过自己相应责任的部分向机动车使用人追偿的，人民法院应予支持。",
        .relatedProvision, "第1条第2款确立所有人、管理人超额先行赔付后的追偿权。"⟩,
       ⟨⟨⟨.registered "cn_03_001", "2020-05-28", 1209, "1"⟩,
          "因租赁、借用等情形机动车所有人、管理人与使用人不是同一人时，发生交通事故造成损害，属于该机动车一方责任的，由机动车使用人承担赔偿责任；机动车所有人、管理人对损害的发生有过错的，承担相应的赔偿责任。"⟩,
        .companionNorm, "《民法典》第1209条为租赁、借用机动车侵权责任上位法基础。"⟩]
     conclusion := "使用人承担全部责任，有过错的所有人、管理人在过错份额内共同承担，实际赔付总和不得超总损失；先行支付超自身份额部分可向使用人追偿。"
     scopeNote := "仅核算属于该机动车一方责任（通常指超出保险赔付后由侵权方承担部分）的数额边界；过错是否存在及具体份额由外部核定。过错份额高于总损失或无过错却填正份额时返回 none。"
     assumptions := ["所有金额以整数分计量，要求 ownerFaultShare ≤ totalLoss 且无过错时 ownerFaultShare = 0。"]
     externalFacts := ["属于该机动车一方责任、被侵权人一并起诉、所有人或管理人过错及其责任份额、已先行支付金额。"] },
   fun i =>
     if !i.ownerAtFault && i.ownerFaultShare > 0 then none
     else if i.ownerFaultShare > i.totalLoss then none
     else
       let ownerCap := if i.ownerAtFault then i.ownerFaultShare else 0
       let recourse := if i.ownerPrepaid > ownerCap then i.ownerPrepaid - ownerCap else 0
       some
         { userTotalLiability := i.totalLoss
           ownerJointCap := ownerCap
           combinedPaymentCap := i.totalLoss
           ownerRecourseAgainstUser := recourse }⟩

/-- 第 1 条：非法输入防御（无过错却给正份额，或过错份额超出总损失）均 fail-closed 返回 none。 -/
theorem art1_invalid_inputs_none (loss share prepaid : Nat) :
    (share > 0 →
      leaseBorrowLiability.expected ⟨loss, false, share, prepaid⟩ = none) ∧
    (share > loss →
      leaseBorrowLiability.expected ⟨loss, true, share, prepaid⟩ = none) := by
  constructor
  · intro h
    simp [leaseBorrowLiability, h]
  · intro h
    simp [leaseBorrowLiability, h]

/-- 第 1 条全称定理：所有人/管理人共同责任上限永不超出总损失，且先行支付恰好等于自身份额时追偿为 0、
多付 1 分即可追偿 1 分。 -/
theorem art1_cap_and_recourse_boundary (loss share : Nat) (hle : share ≤ loss) :
    ∃ r0 r1,
      leaseBorrowLiability.expected ⟨loss, true, share, share⟩ = some r0 ∧
      leaseBorrowLiability.expected ⟨loss, true, share, share + 1⟩ = some r1 ∧
      r0.ownerJointCap ≤ r0.combinedPaymentCap ∧
      r0.ownerRecourseAgainstUser = 0 ∧
      r1.ownerRecourseAgainstUser = 1 := by
  have hnot : ¬ share > loss := Nat.not_lt.mpr hle
  refine ⟨⟨loss, share, loss, 0⟩, ⟨loss, share, loss, 1⟩, ?_, ?_, ?_, rfl, rfl⟩
  · simp [leaseBorrowLiability, hnot]
  · simp [leaseBorrowLiability, hnot]
  · exact hle

/-- 第 1 条：无过错所有人/管理人先行垫付时可全额向使用人追偿。 -/
theorem art1_no_fault_owner_full_recourse (loss prepaid : Nat) :
    leaseBorrowLiability.expected ⟨loss, false, 0, prepaid⟩ =
      some ⟨loss, 0, loss, prepaid⟩ := by
  cases prepaid with
  | zero => simp [leaseBorrowLiability]
  | succ n => simp [leaseBorrowLiability]

/-- 最高法典型案例 1 回放：明知饮酒出借车辆，超出交强险部分 100,000 元由使用人承担全责，
所有人就 40%（40,000 元）共同承担；若所有人垫付 60,000 元，可追偿 20,000 元。 -/
theorem art1_spc_case1_replay :
    leaseBorrowLiability.expected ⟨10_000_000, true, 4_000_000, 6_000_000⟩ =
      some ⟨10_000_000, 4_000_000, 10_000_000, 2_000_000⟩ := by
  decide

/-! ## 3. 第 2 条：“开门杀”乘车人责任纳入第 1213 条三顺位与仅故意可追偿 -/

/-- 第 2 条“开门杀”场景赔付分配输入（金额单位：分）。 -/
@[legal_model] structure DoorOpeningInput where
  passengerDoorHarm : FactStatus
  totalLoss : Nat
  compulsoryLimit : Nat
  commercialLimit : Option Nat
  insurerRaisesNonInsuredDefense : FactStatus
  passengerIntentional : FactStatus
  passengerGrossNegligence : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条“开门杀”赔付顺位与追偿结果。 -/
@[legal_model] structure DoorOpeningResult where
  countsAsMotorVehicleSide : FactStatus
  nonInsuredDefenseRejected : FactStatus
  compulsoryPaid : Nat
  commercialPaid : Nat
  passengerAndDriverRemainder : Nat
  compulsoryInsurerRecourseAllowed : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条规则：乘车人开车门致害归入机动车一方责任，按《民法典》第 1213 条先交强险、
次商业三者险、不足部分由乘车人和驾驶人承担；保险人以乘车人非被保险人或允许的驾驶人抗辩不予支持；
交强险赔付后仅在乘车人故意致害时可向其追偿。 -/
@[legal_model] def doorOpeningLiability :
    LegalModel (DoorOpeningInput → DoorOpeningResult) :=
  ⟨{ source := family.source .enacted2025 2 "1"
       "机动车乘车人开车门致他人损害，被侵权人一并起诉乘车人、驾驶人以及承保该机动车交通事故责任强制保险（以下简称交强险）、第三者责任商业保险（以下简称商业三者险）的保险人，主张乘车人责任属于该机动车一方责任，并依据民法典第一千二百一十三条关于交通事故责任承担主体赔偿顺序的规定，请求由承保交强险的保险人在责任限额范围内予以赔偿、承保商业三者险的保险人按照保险合同的约定予以赔偿的，人民法院应予支持；保险人以乘车人不属于被保险人或者其允许的驾驶人为由抗辩不承担赔偿责任的，人民法院对该抗辩不予支持。赔偿后不足的，由乘车人、驾驶人依据民法典第七编侵权责任的规定承担赔偿责任。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 2 "2"
          "承保交强险的保险人承担赔偿责任后向乘车人追偿的，人民法院不予支持，但是损害是因乘车人故意造成的除外。",
        .relatedProvision, "第2条第2款将交强险保险人向乘车人追偿严格限定于乘车人故意情形。"⟩,
       ⟨⟨⟨.registered "cn_03_001", "2020-05-28", 1213, "1"⟩,
          "机动车发生交通事故造成损害，属于该机动车一方责任的，先由承保机动车强制保险的保险人在强制保险责任限额范围内予以赔偿；不足部分，由承保机动车商业保险的保险人按照保险合同的约定予以赔偿；仍然不足或者没有投保机动车商业保险的，由侵权人赔偿。"⟩,
        .companionNorm, "《民法典》第1213条三层赔偿顺位。"⟩]
     conclusion := "乘车人开门致害属于机动车一方责任，依次由交强险、商业三者险、乘车人及驾驶人赔付；保险人身份抗辩不成立；交强险仅可向故意致害乘车人追偿。"
     scopeNote := "商业险免责条款、乘车人与驾驶人内部份额划分及交强险三分项细目另核；乘车人重大过失但非故意时，第2条第2款仍不支持交强险追偿。"
     externalFacts := ["乘车人开车门致害事实、交强险与商业三者险限额、乘车人是否故意致害。"] },
   fun i =>
     let c1 := min i.totalLoss i.compulsoryLimit
     let rem1 := i.totalLoss - c1
     let c2 := match i.commercialLimit with
       | some cap => min rem1 cap
       | none => 0
     let c3 := rem1 - c2
     { countsAsMotorVehicleSide := i.passengerDoorHarm
       nonInsuredDefenseRejected := i.passengerDoorHarm.and i.insurerRaisesNonInsuredDefense
       compulsoryPaid := c1
       commercialPaid := c2
       passengerAndDriverRemainder := c3
       compulsoryInsurerRecourseAllowed := i.passengerDoorHarm.and i.passengerIntentional }⟩

/-- 第 2 条金额守恒全称定理：交强险、商业三者险与乘车人/驾驶人兜底三层赔付之和恒等于总损失，且各层不超限额。 -/
theorem art2_three_tier_conservation (i : DoorOpeningInput) :
    let r := doorOpeningLiability.expected i
    r.compulsoryPaid + r.commercialPaid + r.passengerAndDriverRemainder = i.totalLoss ∧
    r.compulsoryPaid ≤ i.compulsoryLimit ∧
    (match i.commercialLimit with
      | some cap => r.commercialPaid ≤ cap
      | none => r.commercialPaid = 0) := by
  dsimp [doorOpeningLiability]
  cases hcom : i.commercialLimit with
  | none =>
    simp [Nat.min_le_right]
    omega
  | some cap =>
    simp [Nat.min_le_right]
    omega

/-- 第 2 条第 2 款关键边界：即便乘车人构成重大过失，只要非故意，交强险保险人追偿仍不予支持；
唯乘车人故意致害时方支持追偿。 -/
theorem art2_recourse_requires_intent_not_gross_negligence
    (loss c1 : Nat) (c2 : Option Nat) (defRaise : FactStatus) :
    (doorOpeningLiability.expected ⟨.established, loss, c1, c2, defRaise, .negated, .established⟩).compulsoryInsurerRecourseAllowed = .negated ∧
    (doorOpeningLiability.expected ⟨.established, loss, c1, c2, defRaise, .established, .negated⟩).compulsoryInsurerRecourseAllowed = .established := by
  simp [doorOpeningLiability, FactStatus.and]

/-- 最高法典型案例 2 回放：总损失 350,000 元，交强险限额 200,000 元，商业三者险限额 120,000 元，
保险公司合计赔付 320,000 元（身份抗辩被驳回），不足 30,000 元由乘车人与驾驶人承担，且非故意不得追偿。 -/
theorem art2_spc_case2_replay :
    doorOpeningLiability.expected
      ⟨.established, 35_000_000, 20_000_000, some 12_000_000, .established, .negated, .negated⟩ =
      ⟨.established, .established, 20_000_000, 12_000_000, 3_000_000, .negated⟩ := by
  decide

/-! ## 4. 第 3 条：“好意同乘”减责边界与事故认定书防假阳性护栏 -/

/-- 第 3 条好意同乘输入。显式区分交警事故认定书“全责/主责”结论与全案综合认定的故意/重大过失。 -/
@[legal_model] structure GratuitousRideV2Input where
  nonOperatingVehicle : FactStatus
  gratuitousPassenger : FactStatus
  motorVehicleSideLiability : FactStatus
  trafficPoliceFullOrMainFault : FactStatus
  comprehensiveIntentOrGrossNegligence : FactStatus
  deriving DecidableEq, Repr

/-- 第 3 条第 1 款规则：非营运机动车无偿搭乘致害且属本方责任，无故意或重大过失时支持减轻使用人赔偿责任。 -/
@[legal_model] def gratuitousRideReduction :
    LegalModel (GratuitousRideV2Input → FactStatus) :=
  ⟨{ source := family.source .enacted2025 3 "1"
       "非营运机动车发生交通事故造成无偿搭乘人损害，对于该机动车一方责任，被侵权人起诉机动车使用人承担，机动车使用人主张减轻自身赔偿责任的，人民法院应予支持。但是，机动车使用人有故意或者重大过失的除外。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 3 "2"
          "被侵权人以公安机关交通管理部门制作的交通事故认定书认定该机动车一方负全部责任或者主要责任为由，主张机动车使用人构成前款规定的故意或者重大过失的，人民法院应当综合交通事故认定书、事故形成原因、机动车使用人的具体行为等进行认定。",
        .relatedProvision, "第3条第2款阻断仅凭交警全责/主责认定直接推定故意或重大过失的假阳性。"⟩,
       ⟨⟨⟨.registered "cn_03_001", "2020-05-28", 1217, "1"⟩,
          "非营运机动车发生交通事故造成无偿搭乘人损害，属于该机动车一方责任的，应当减轻其赔偿责任，但是机动车使用人有故意或者重大过失的除外。"⟩,
        .companionNorm, "《民法典》第1217条好意同乘上位法规则。"⟩]
     conclusion := "非营运、无偿搭乘、属该机动车一方责任且无故意或重大过失时支持减责；交警全责或主责认定不直接等同于故意或重大过失。"
     scopeNote := "仅判定是否支持减责，不硬编码具体减责比例；综合认定的故意或重大过失未查明时保持 undetermined。"
     externalFacts := ["车辆非营运性质、无偿搭乘事实、本方责任、结合事故成因与具体行为综合核定的主观过错。"] },
   fun i =>
     FactStatus.all
       [i.nonOperatingVehicle, i.gratuitousPassenger, i.motorVehicleSideLiability,
        i.comprehensiveIntentOrGrossNegligence.not]⟩

/-- 第 3 条第 2 款防假阳性护栏：单独依据交警事故认定书“全责/主责”，在未综合事故成因与具体行为核定前，
是否构成故意或重大过失保持未决（`.undetermined`），绝不自动推定成立。 -/
@[legal_model] def faultFromTrafficReportAlone :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .enacted2025 3 "2"
       "被侵权人以公安机关交通管理部门制作的交通事故认定书认定该机动车一方负全部责任或者主要责任为由，主张机动车使用人构成前款规定的故意或者重大过失的，人民法院应当综合交通事故认定书、事故形成原因、机动车使用人的具体行为等进行认定。"
     methods := [.literal]
     conclusion := "单凭交警全责或主责认定书不能直接认定构成故意或重大过失；必须综合事故成因与具体行为核定。"
     scopeNote := "若综合审查已有明确结论（established 或 negated），采综合结论；若仅见交警全责/主责而未综合核定，返回 undetermined。"
     externalFacts := ["交通事故认定书责任划分、综合事故成因与具体行为后的司法认定。"] },
   fun _reportFullOrMain comprehensiveFinding => comprehensiveFinding⟩

/-- 第 3 条全称充要定理：支持好意同乘减责当且仅当非营运、无偿搭乘、属本方责任且综合认定无故意或重大过失。 -/
theorem art3_reduction_iff (i : GratuitousRideV2Input) :
    gratuitousRideReduction.expected i = .established ↔
      i.nonOperatingVehicle = .established ∧
      i.gratuitousPassenger = .established ∧
      i.motorVehicleSideLiability = .established ∧
      i.comprehensiveIntentOrGrossNegligence = .negated := by
  simp only [gratuitousRideReduction, FactStatus.all, FactStatus.and_eq_established_iff,
    factNot_eq_established_iff, and_true]

/-- 第 3 条第 2 款防假阳性定理：即便交警认定书为全责或主责，只要综合审查认定无故意或重大过失，
减责仍予支持；未完成综合审查时，故意或重大过失保持未决而不自动推定成立。 -/
theorem art3_police_report_alone_no_false_positive :
    faultFromTrafficReportAlone.expected .established .undetermined = .undetermined ∧
    gratuitousRideReduction.expected ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    gratuitousRideReduction.expected ⟨.established, .established, .established, .established, .established⟩ = .negated := by
  decide

/-- 最高法典型案例 3 精确算例回放：李某诉张某案（交警单方全责，法院综合午间犯困排除故意/重大过失，
减责至 80%：医疗费 46,500 元 × 80% − 已付 13,500 元 = 23,700 元，精确到分）。 -/
theorem art3_spc_case3_replay :
    gratuitousRideReduction.expected ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    (4_650_000 * 80 / 100 - 1_350_000 = 2_370_000) := by
  decide

/-! ## 5. 第 4 条：驾驶证超过有效期但尚未注销期间的保险责任 -/

/-- 第 4 条驾驶证逾期未注销输入。 -/
@[legal_model] structure ExpiredLicenseInput where
  licenseExpired : FactStatus
  licenseRevokedOrCancelled : FactStatus
  insurerRefusesSolelyForExpiry : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条规则：驾驶证超过有效期但尚未被注销期间发生交通事故，保险人仅以驾驶证超期为由拒赔交强险或商业三者险的，
人民法院不予支持。 -/
@[legal_model] def expiredUnrevokedLicenseDefenseRejected :
    LegalModel (ExpiredLicenseInput → FactStatus) :=
  ⟨{ source := family.source .enacted2025 4 "1"
       "机动车在驾驶人驾驶证超过有效期但是尚未被注销期间，发生交通事故造成他人损害，被侵权人主张承保交强险、商业三者险的保险人承担保险责任，保险人仅以机动车驾驶人的驾驶证超过有效期为由拒绝承担保险责任的，人民法院不予支持。"
     methods := [.literal]
     conclusion := "驾驶证超期但尚未注销期间出险，保险人仅以超期拒赔的抗辩不予支持；若已被注销则不落入本条保护。"
     scopeNote := "仅排除‘仅以超过有效期为由’的拒赔抗辩；驾驶证已被注销或存在其他独立法定免责事由的另核。"
     externalFacts := ["出险时驾驶证是否超过有效期、是否已被公安交管部门注销、保险人拒赔理由是否仅系超期。"] },
   fun i =>
     FactStatus.all
       [i.licenseExpired, i.licenseRevokedOrCancelled.not, i.insurerRefusesSolelyForExpiry]⟩

theorem art4_expired_not_cancelled_iff (i : ExpiredLicenseInput) :
    expiredUnrevokedLicenseDefenseRejected.expected i = .established ↔
      i.licenseExpired = .established ∧
      i.licenseRevokedOrCancelled = .negated ∧
      i.insurerRefusesSolelyForExpiry = .established := by
  simp only [expiredUnrevokedLicenseDefenseRejected, FactStatus.all, FactStatus.and_eq_established_iff,
    factNot_eq_established_iff, and_true]

theorem art4_cancelled_license_outside_protection :
    expiredUnrevokedLicenseDefenseRejected.expected ⟨.established, .established, .established⟩ = .negated ∧
    expiredUnrevokedLicenseDefenseRejected.expected ⟨.established, .negated, .established⟩ = .established ∧
    expiredUnrevokedLicenseDefenseRejected.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 6. 第 5 条：工程专项作业机动车四象限赔付矩阵 -/

/-- 第 5 条工程专项作业车事故场景与商业险输入。
显式拆分为道路内通行交通事故、作业时非因交通事故、道路外通行三项互斥或独立核定的事实状态。 -/
@[legal_model] structure SpecialWorkVehicleInput where
  roadTrafficAccident : FactStatus
  workOperationNonTraffic : FactStatus
  offRoadTransitAccident : FactStatus
  totalLoss : Nat
  specialCommercialLimit : Option Nat
  deriving DecidableEq, Repr

/-- 第 5 条核算结果：交强险是否支持、是否系比照适用交强险条例第 43 条、特种车商业险与侵权人兜底金额。 -/
@[legal_model] structure SpecialWorkVehicleResult where
  compulsoryInsuranceSupported : FactStatus
  viaOffRoadAnalogy : FactStatus
  specialCommercialPaid : Nat
  tortfeasorRemainder : Nat
  deriving DecidableEq, Repr

/-- 第 5 条规则：
- 第 1 款：工程专项作业机动车发生道路交通事故 → 交强险支持；
- 第 2 款前段：作业时非因交通事故致害 → 交强险不支持；
- 第 2 款但书：在道路以外的地方通行时发生事故 → 比照《交强险条例》第 43 条支持交强险；
- 第 3 款：特种车三者险按合同赔付，不足部分由侵权人承担。 -/
@[legal_model] def specialWorkVehicleLiability :
    LegalModel (SpecialWorkVehicleInput → SpecialWorkVehicleResult) :=
  ⟨{ source := family.source .enacted2025 5 "1"
       "起重、升降等工程专项作业机动车发生交通事故造成他人损害，被侵权人主张保险人在交强险责任限额范围内承担赔偿责任的，人民法院应予支持。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 5 "2"
          "前款规定的机动车作业时非因交通事故造成他人损害，被侵权人主张保险人在交强险责任限额范围内承担赔偿责任的，人民法院不予支持；但是，该机动车在道路以外的地方通行时发生事故造成他人损害，被侵权人主张保险人在交强险责任限额范围内承担赔偿责任的，人民法院依照《机动车交通事故责任强制保险条例》第四十三条的规定，比照适用该条例予以支持。",
        .relatedProvision, "第5条第2款划清作业致害（排除交强险）与道路外通行致害（比照支持交强险）的边界。"⟩,
       ⟨family.source .enacted2025 5 "3"
          "被侵权人按照特种车第三者责任保险等保险合同约定请求保险人承担赔偿责任的，人民法院依法予以支持。赔偿后仍然不足的，被侵权人依据损害赔偿法律规定请求侵权人承担责任的，人民法院应予支持。",
        .relatedProvision, "第5条第3款规定特种车商业险与侵权人兜底赔偿顺序。"⟩]
     conclusion := "工程专项作业车在道路内发生交通事故或道路外通行时发生事故，交强险均予支持；作业时非因交通事故致害，交强险不予支持，改按特种车商业险及侵权人兜底顺序赔付。"
     scopeNote := "当同一输入同时满足道路外通行与作业非交通冲突标记时，道路内交通事故与道路外通行优先触发交强险支持，作业非交通且非通行时明确否定交强险；特种车商业险限额按个案合同输入。"
     externalFacts := ["事故发生于道路内通行、道路外通行抑或单纯静态作业、特种车商业险合同限额。"] },
   fun i =>
     let compulsory :=
       (i.roadTrafficAccident.or i.offRoadTransitAccident)
     let compulsoryDecision :=
       match compulsory with
       | .established => .established
       | .negated =>
         match i.workOperationNonTraffic with
         | .established => .negated
         | _ => .negated
       | .undetermined => .undetermined
     let c2 := match i.specialCommercialLimit with
       | some cap => min i.totalLoss cap
       | none => 0
     let c3 := i.totalLoss - c2
     { compulsoryInsuranceSupported := compulsoryDecision
       viaOffRoadAnalogy := i.roadTrafficAccident.not.and i.offRoadTransitAccident
       specialCommercialPaid := c2
       tortfeasorRemainder := c3 }⟩

/-- 第 5 条四象限核心定理：精确区分道路内交通、道路外通行（比照第 43 条）、单纯作业非交通三种情形。 -/
theorem art5_quadrant_matrix (loss : Nat) (cap : Option Nat) :
    (specialWorkVehicleLiability.expected ⟨.established, .negated, .negated, loss, cap⟩).compulsoryInsuranceSupported = .established ∧
    (specialWorkVehicleLiability.expected ⟨.negated, .negated, .established, loss, cap⟩).compulsoryInsuranceSupported = .established ∧
    (specialWorkVehicleLiability.expected ⟨.negated, .negated, .established, loss, cap⟩).viaOffRoadAnalogy = .established ∧
    (specialWorkVehicleLiability.expected ⟨.negated, .established, .negated, loss, cap⟩).compulsoryInsuranceSupported = .negated := by
  simp [specialWorkVehicleLiability, FactStatus.or, FactStatus.and, FactStatus.not]

/-- 第 5 条第 3 款金额守恒全称定理：特种车商业三者险赔付与侵权人兜底之和恒等于待赔损失。 -/
theorem art5_special_commercial_conservation (i : SpecialWorkVehicleInput) :
    let r := specialWorkVehicleLiability.expected i
    r.specialCommercialPaid + r.tortfeasorRemainder = i.totalLoss := by
  dsimp [specialWorkVehicleLiability]
  cases h : i.specialCommercialLimit with
  | none => simp
  | some cap =>
    simp
    omega

/-- 最高法典型案例 4 回放：混凝土搅拌车在封闭工地内部倒车碾伤施工员（道路外通行，非道路交通事故），
依法比照《交强险条例》第 43 条支持交强险赔付。 -/
theorem art5_spc_case4_replay :
    let r := specialWorkVehicleLiability.expected ⟨.negated, .negated, .established, 18_000_000, none⟩
    r.compulsoryInsuranceSupported = .established ∧ r.viaOffRoadAnalogy = .established := by
  decide

/-! ## 7. 第 6–7 条：超龄误工费与诉中因他因死亡的定型化残疾赔偿金 -/

/-- 第 6 条规则：被侵权人超过法定退休年龄，但有证据证明因交通事故产生误工损失的，支持误工费请求。 -/
@[legal_model] def overRetirementLostWages :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .enacted2025 6 "1"
       "被侵权人超过法定退休年龄，但是有证据证明因交通事故产生误工损失并请求侵权人赔偿的，人民法院应予支持。"
     methods := [.literal]
     conclusion := "超过法定退休年龄本身不阻断误工费请求；只要有证据证明因交通事故产生误工损失，应予支持。"
     scopeNote := "仅确立超龄不排除误工费的请求支持条件；未超龄劳动者依一般侵权规则另核，误工费具体数额依证据核定。"
     externalFacts := ["是否超过法定退休年龄、是否存在证明因交通事故产生误工损失的充分证据。"] },
   fun _overRetirementAge provedLostWages => provedLostWages⟩

theorem art6_over_retirement_iff (ageFlag evidence : FactStatus) :
    overRetirementLostWages.expected ageFlag evidence = .established ↔
      evidence = .established := by
  rfl

/-- 第 7 条规则：被侵权人因交通事故致残后，在诉讼期间又因其他原因死亡，
仍应按《人身损害赔偿解释》第 12 条定型化标准计算残疾赔偿金。 -/
@[legal_model] def disabilityAfterUnrelatedDeath :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := family.source .enacted2025 7 "1"
       "被侵权人因交通事故致残后，又因其他原因在道路交通事故损害赔偿案件诉讼期间死亡，赔偿权利人主张按照《最高人民法院关于审理人身损害赔偿案件适用法律若干问题的解释》第十二条关于残疾赔偿金赔偿的标准计算残疾赔偿金的，人民法院应予支持。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "personal_injury_interp"
            "最高人民法院关于审理人身损害赔偿案件适用法律若干问题的解释",
          "2022-02-15", 12, "1"⟩,
         "残疾赔偿金根据受害人丧失劳动能力程度或者伤残等级，按照受诉法院所在地上一年度城镇居民人均可支配收入标准，自定残之日起按二十年计算。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。"⟩,
        .companionNorm, "《人身损害赔偿解释》第12条第1款定型化残疾赔偿金标准。"⟩]
     conclusion := "因交通事故致残后于诉讼期间因他因死亡，不因实际存活时间缩短而折减，仍按人损解释第12条定型化标准计赔。"
     scopeNote := "前提是确已因交通事故致残且系诉讼期间因其他原因死亡；因交通事故本身致死的应按死亡赔偿金规则另核。"
     externalFacts := ["因交通事故致残、诉讼期间因其他原因死亡。"] },
   fun disabledFromAccident diedOfOtherCauseDuringLitigation =>
     disabledFromAccident.and diedOfOtherCauseDuringLitigation⟩

theorem art7_standardized_disability_iff (d o : FactStatus) :
    disabilityAfterUnrelatedDeath.expected d o = .established ↔
      d = .established ∧ o = .established :=
  FactStatus.and_eq_established_iff d o

/-! ## 8. 第 8 条：多被扶养人生活费精确计算顺序、旧口径分歧证明与跨年边界 -/

/-- 单个被扶养人参数：`coSupporters` 为包括被侵权人在内的共同扶养义务人数（须 ≥ 1），
`remainingYears` 为该被扶养人法定剩余扶养年限（未成年人至 18 周岁，成年按 20/递减/5 年）。 -/
@[legal_model] structure DependentSpec where
  coSupporters : Nat
  remainingYears : Nat
  deriving DecidableEq, Repr

/-- 第 8 条年度计算输入：`annualConsumptionCents` 为上一年度城镇居民人均消费支出（分），
`disabilityPct` 为被侵权人丧失劳动能力程度百分比（`0..100`，如五级伤残 = 60，一级/死亡 = 100）。 -/
@[legal_model] structure MultipleDependentsAnnualInput where
  annualConsumptionCents : Nat
  disabilityPct : Nat
  dependents : List DependentSpec
  deriving DecidableEq, Repr

/-- 第 8 条法定单年计算（分）：先依丧失劳动能力程度计算单个被扶养人年生活费，再相加，
最后以不超过上一年度城镇居民人均消费支出额为限。参数非法（`disabilityPct > 100` 或任一 `coSupporters = 0`）返回 `none`。 -/
@[legal_model] def dependentAnnualCapArt8 :
    LegalModel (MultipleDependentsAnnualInput → Option Nat) :=
  ⟨{ source := family.source .enacted2025 8 "1"
       "交通事故被侵权人有多个被扶养人的，确定被扶养人的生活费，应当根据被侵权人丧失劳动能力程度计算出单个被扶养人生活费，再将各被扶养人生活费相加，相加后年赔偿总额以不超过上一年度城镇居民人均消费支出额为限。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "personal_injury_interp"
            "最高人民法院关于审理人身损害赔偿案件适用法律若干问题的解释",
          "2022-02-15", 17, "2"⟩,
         "被扶养人是指受害人依法应当承担扶养义务的未成年人或者丧失劳动能力又无其他生活来源的成年近亲属。被扶养人还有其他扶养人的，赔偿义务人只赔偿受害人依法应当负担的部分。被扶养人有数人的，年赔偿总额累计不超过上一年度城镇居民人均消费支出额。"⟩,
        .companionNorm, "《人身损害赔偿解释》第17条第2款为多被扶养人分担与年封顶上位司法解释。"⟩]
     conclusion := "先按被侵权人丧失劳动能力程度与扶养份额计算单个被扶养人年生活费，再求和，最后按上年度城镇居民人均消费支出额封顶。"
     scopeNote := "逐项整分向下取整仅用于实际分金额结算；无舍入误差的通分对比另见 exactNumerator 证明。不同被扶养人剩余年限不同时的跨年叠加方式原文未明示，另见跨年候选解释对照。"
     assumptions := ["要求 disabilityPct ≤ 100 且每名被扶养人 coSupporters ≥ 1；否则 fail-closed 返回 none。"]
     externalFacts := ["受诉法院所在地上一年度城镇居民人均消费支出、伤残等级对应丧失劳动能力程度、各被扶养人资格与共同扶养人数。"] },
   fun i =>
     if i.disabilityPct > 100 || i.dependents.any (fun d => d.coSupporters == 0) then none
     else
       let perPerson := i.dependents.map (fun d =>
         (i.annualConsumptionCents * i.disabilityPct) / (100 * d.coSupporters))
       some (min (sumNat perPerson) i.annualConsumptionCents)⟩

/-- 旧实务常见歧义口径（仅作对照研究，非现行规则）：先按全额扶养份额相加并按年消费支出封顶，
再乘以被侵权人丧失劳动能力程度。 -/
@[legal_model] def legacyCapBeforeDisability :
    LegalModel (MultipleDependentsAnnualInput → Option Nat) :=
  ⟨{ source := dependentAnnualCapArt8.reading.source
     methods := [.systematic, .historical]
     supporting := dependentAnnualCapArt8.reading.supporting
     conclusion := "对照旧实务中先封顶再乘伤残系数的歧义算式，用于量化第8条统一口径后对受害人权益的精确提升幅度。"
     scopeNote := "仅为历史实务分歧对照组，不得作为《道交解释（二）》施行后的现行计算口径。"
     assumptions := ["同第8条输入域约束。"] },
   fun i =>
     if i.disabilityPct > 100 || i.dependents.any (fun d => d.coSupporters == 0) then none
     else
       let fullShares := i.dependents.map (fun d => i.annualConsumptionCents / d.coSupporters)
       let cappedFull := min (sumNat fullShares) i.annualConsumptionCents
       some ((cappedFull * i.disabilityPct) / 100)⟩

/-- 精确有理数通分对比（针对共同扶养人数统一或已化简为同分母 `k` 的份额权重列表 `weights`）：
设每名被扶养人全额份额为 `w_j / D`，消费支出为 `c`，伤残百分比为 `d / 100`。
第 8 条口径通分分子为 `min (∑ w_j * d) (c * 100)`，旧口径通分分子为 `(min (∑ w_j) c) * d`。 -/
@[legal_model] def exactAnnualCompare :
    LegalModel (Nat → Nat → List Nat → Nat × Nat) :=
  ⟨{ source := dependentAnnualCapArt8.reading.source
     methods := [.literal, .systematic]
     conclusion := "在零舍入误差的通分整数分子空间内精确比较第8条（先乘系数再相加封顶）与旧歧义口径（先相加封顶再乘系数）。"
     scopeNote := "输入 weights 为各被扶养人按同分母折算后的未乘伤残系数年额，返回 (第8条分子, 旧口径分子)。" },
   fun annualCap disabilityPct fullWeights =>
     let art8Num := min (sumNat (fullWeights.map (· * disabilityPct))) (annualCap * 100)
     let legacyNum := min (sumNat fullWeights) annualCap * disabilityPct
     (art8Num, legacyNum)⟩

/-- 第 8 条全称上界定理：对任意合法输入，第 8 条算出的年赔偿总额永不超过上年度城镇居民人均消费支出。 -/
theorem art8_annual_bounded (i : MultipleDependentsAnnualInput) (v : Nat)
    (h : dependentAnnualCapArt8.expected i = some v) :
    v ≤ i.annualConsumptionCents := by
  unfold dependentAnnualCapArt8 at h
  dsimp at h
  split at h
  · cases h
  · injection h with hv
    subst hv
    exact Nat.min_le_right _ _

/-- 第 8 条参数防御定理：伤残系数大于 100 或存在共同扶养人数为 0 时 fail-closed 返回 none。 -/
theorem art8_invalid_params_none (c : Nat) :
    dependentAnnualCapArt8.expected ⟨c, 101, [⟨1, 10⟩]⟩ = none ∧
    dependentAnnualCapArt8.expected ⟨c, 60, [⟨0, 10⟩]⟩ = none ∧
    legacyCapBeforeDisability.expected ⟨c, 101, [⟨1, 10⟩]⟩ = none ∧
    legacyCapBeforeDisability.expected ⟨c, 60, [⟨0, 10⟩]⟩ = none := by
  simp [dependentAnnualCapArt8, legacyCapBeforeDisability]

/-- 第 8 条核心数学全称定理（零舍入误差）：对任意年消费支出 `c`、任意伤残百分比 `d ≤ 100`
及任意多名被扶养人份额列表 `ws`，第 8 条口径恒大于等于旧歧义口径（“更有利于受害人”的严格数学证明）。 -/
theorem art8_ge_legacy_exact (c d : Nat) (ws : List Nat) (hd : d ≤ 100) :
    (exactAnnualCompare.expected c d ws).2 ≤ (exactAnnualCompare.expected c d ws).1 := by
  dsimp [exactAnnualCompare]
  rw [sumNat_map_mul]
  exact min_mul_le_mul_min (sumNat ws) c d 100 hd

/-- 第 8 条严格优势具体反例：年消费支出 30,000 元（3,000,000 分），五级伤残（60%），
3 名独自扶养被扶养人：第 8 条年赔付 30,000 元，旧歧义口径仅 18,000 元，年差额 12,000 元（40%），
按 20 年计总额差 240,000 元！临界校验：若仅 1 名被扶养人（未超上限），两口径完全相等（18,000 元）。 -/
theorem art8_strictly_better_concrete_and_equal_under_cap :
    dependentAnnualCapArt8.expected ⟨3_000_000, 60, [⟨1, 20⟩, ⟨1, 20⟩, ⟨1, 20⟩]⟩ = some 3_000_000 ∧
    legacyCapBeforeDisability.expected ⟨3_000_000, 60, [⟨1, 20⟩, ⟨1, 20⟩, ⟨1, 20⟩]⟩ = some 1_800_000 ∧
    (3_000_000 - 1_800_000 = 1_200_000) ∧
    dependentAnnualCapArt8.expected ⟨3_000_000, 60, [⟨1, 20⟩]⟩ = some 1_800_000 ∧
    legacyCapBeforeDisability.expected ⟨3_000_000, 60, [⟨1, 20⟩]⟩ = some 1_800_000 ∧
    dependentAnnualCapArt8.expected ⟨3_000_000, 100, [⟨1, 20⟩, ⟨1, 20⟩]⟩ = some 3_000_000 ∧
    legacyCapBeforeDisability.expected ⟨3_000_000, 100, [⟨1, 20⟩, ⟨1, 20⟩]⟩ = some 3_000_000 := by
  decide

/-! ### 第 8 条反隐藏冲突边界：多名被扶养人剩余扶养年限不同时的跨年总额叠加口径

第 8 条仅明文规定“年赔偿总额以不超过上一年度城镇居民人均消费支出额为限”，未明文写明当多名被扶养人
剩余扶养年限不同（例如子女 8 年、父母 15 年）时，应“逐年分段叠加封顶”抑或“按每人总年限累加后与单年上限×最大年限比较”。
依据反隐藏冲突铁律，此处显性并列两种候选读法并登记为 `unverified` 待法学复核，不隐性收窄为同一年限。 -/

@[legal_auxiliary "逐年分段计算第 t 年（1-indexed）仍在扶养期内的被扶养人年赔付封顶额"]
private def yearSliceCap (c d yearIdx : Nat) (deps : List DependentSpec) : Nat :=
  let active := deps.filter (fun dep => yearIdx ≤ dep.remainingYears)
  let perPerson := active.map (fun dep => (c * d) / (100 * dep.coSupporters))
  min (sumNat perPerson) c

/-- 候选口径 1（逐年分段封顶法）：按第 1 年至最长剩余年限逐年分别套用第 8 条年封顶再汇总。 -/
@[legal_model] def multiYearPiecewiseCap :
    LegalModel (MultipleDependentsAnnualInput → Option Nat) :=
  ⟨{ source := dependentAnnualCapArt8.reading.source
     methods := [.literal, .systematic]
     conclusion := "逐年分段法：对每一年仅汇总该年仍在扶养期内的被扶养人单人年额并按年消费支出封顶，再累加各年。"
     scopeNote := "第8条仅明定‘年赔偿总额’封顶，本函数代表逐年分段执行年封顶的候选口径，须待法学复核确认。"
     assumptions := ["假设各被扶养人扶养期间均自同一年度起算，且 disabilityPct ≤ 100、coSupporters ≥ 1。"] },
   fun i =>
     if i.disabilityPct > 100 || i.dependents.any (fun d => d.coSupporters == 0) then none
     else
       let maxY := i.dependents.foldl (fun acc dep => max acc dep.remainingYears) 0
       let years := (List.range maxY).map (fun k => yearSliceCap i.annualConsumptionCents i.disabilityPct (k + 1) i.dependents)
       some (sumNat years)⟩

/-- 候选口径 2（按最长年限整体封顶对照组）：先算每人总生活费之和，再与“年消费支出 × 最长剩余年限”比较取小。 -/
@[legal_model] def multiYearGlobalCapControl :
    LegalModel (MultipleDependentsAnnualInput → Option Nat) :=
  ⟨{ source := dependentAnnualCapArt8.reading.source
     methods := [.systematic]
     conclusion := "整体年限封顶对照：先累计各被扶养人全期生活费，再按年消费支出乘最长剩余年限封顶。"
     scopeNote := "用于与逐年分段法暴露差异；在年限不等且前期超限、后期未超限时，本法会隐性用后期空余额度透支前期年上限。"
     assumptions := ["同逐年分段法输入域约束。"] },
   fun i =>
     if i.disabilityPct > 100 || i.dependents.any (fun d => d.coSupporters == 0) then none
     else
       let maxY := i.dependents.foldl (fun acc dep => max acc dep.remainingYears) 0
       let rawSum := sumNat (i.dependents.map (fun dep =>
         ((i.annualConsumptionCents * i.disabilityPct) / (100 * dep.coSupporters)) * dep.remainingYears))
       some (min rawSum (i.annualConsumptionCents * maxY))⟩

/-- 第 8 条跨年不同年限双候选解释对（记录型包装，均标为 `.unverified` 待法学复核）。 -/
@[legal_model] structure Art8MultiYearCandidatePair where
  piecewise : CnLaw.Interpretation.Candidate (MultipleDependentsAnnualInput × Nat)
  globalCap : CnLaw.Interpretation.Candidate (MultipleDependentsAnnualInput × Nat)

@[legal_model] def art8MultiYearCandidates :
    LegalModel Art8MultiYearCandidatePair :=
  ⟨{ source := dependentAnnualCapArt8.reading.source
     methods := [.literal, .systematic]
     conclusion := "登记第8条跨年不同剩余扶养年限的两种候选读法，均标为 unverified 待法学复核。"
     scopeNote := "反隐藏冲突：原文仅明定年赔偿总额封顶，未明文规定跨年不同年限的汇总方式，故显性并列候选解释而不私自收窄输入域。" },
   { piecewise :=
       { id := "art8_multiyear_piecewise"
         provisionId := "traffic_accident_interp2#8.1"
         methods := [.literal, .systematic]
         basis :=
           { kind := .judicialInterpretation
             sourceTitle := "最高人民法院关于审理道路交通事故损害赔偿案件适用法律若干问题的解释（二）"
             documentNumber := "法释〔2026〕9号"
             effectiveDate := some 20260630
             scopeNote := "逐年分段套用第8条年封顶再汇总（候选读法，待法学复核）。" }
         status := .unverified
         applies := fun p => p.1.disabilityPct ≤ 100 ∧ ∀ d ∈ p.1.dependents, d.coSupporters > 0
         holds := fun p => multiYearPiecewiseCap.expected p.1 = some p.2 }
     globalCap :=
       { id := "art8_multiyear_global_cap"
         provisionId := "traffic_accident_interp2#8.1"
         methods := [.systematic]
         basis :=
           { kind := .doctrinalOpinion
             sourceTitle := "实务整体年限封顶对照口径"
             documentNumber := ""
             effectiveDate := some 20260630
             scopeNote := "先累计全期金额再按年上限乘最长年限封顶（对照组，待法学复核）。" }
         status := .unverified
         applies := fun p => p.1.disabilityPct ≤ 100 ∧ ∀ d ∈ p.1.dependents, d.coSupporters > 0
         holds := fun p => multiYearGlobalCapControl.expected p.1 = some p.2 } }⟩

/-- 第 8 条跨年不同年限分歧与边界护栏定理（反隐藏冲突见证）：
年消费支出 30,000 元，五级伤残（60%），2 名独自扶养被扶养人（子女剩 8 年、老人剩 15 年）：
- 前 8 年每年二人合计 36,000 元受年封顶限为 30,000 元（8 × 30,000 = 240,000 元）；
- 后 7 年仅剩老人 1 人每年 18,000 元（7 × 18,000 = 126,000 元）；
- 逐年分段法总额为 366,000 元，而整体年限封顶误算为 414,000 元，差额 48,000 元；
- 同时验证伤残 100% 合法、伤残 101% 与零扶养人返回 none、以及候选解释适用域与施行生效日边界。 -/
theorem art8_multiyear_divergence_witness :
    let inp : MultipleDependentsAnnualInput := ⟨3_000_000, 60, [⟨1, 8⟩, ⟨1, 15⟩]⟩
    let pair := art8MultiYearCandidates.expected
    multiYearPiecewiseCap.expected inp = some 36_600_000 ∧
    multiYearGlobalCapControl.expected inp = some 41_400_000 ∧
    multiYearPiecewiseCap.expected ⟨3_000_000, 100, [⟨1, 2⟩]⟩ = some 6_000_000 ∧
    multiYearGlobalCapControl.expected ⟨3_000_000, 100, [⟨1, 2⟩]⟩ = some 6_000_000 ∧
    multiYearPiecewiseCap.expected ⟨3_000_000, 101, [⟨1, 2⟩]⟩ = none ∧
    multiYearPiecewiseCap.expected ⟨3_000_000, 60, [⟨0, 2⟩]⟩ = none ∧
    multiYearGlobalCapControl.expected ⟨3_000_000, 101, [⟨1, 2⟩]⟩ = none ∧
    multiYearGlobalCapControl.expected ⟨3_000_000, 60, [⟨0, 2⟩]⟩ = none ∧
    pair.piecewise.status = .unverified ∧
    pair.globalCap.status = .unverified ∧
    pair.piecewise.basis.activeOn 20260629 = false ∧
    pair.piecewise.basis.activeOn 20260630 = true ∧
    ¬ pair.piecewise.applies (⟨3_000_000, 101, [⟨1, 8⟩]⟩, 0) ∧
    ¬ pair.piecewise.applies (⟨3_000_000, 60, [⟨0, 8⟩]⟩, 0) ∧
    CnLaw.Interpretation.DisagreeOn
      pair.piecewise.applies
      pair.piecewise.holds
      pair.globalCap.holds := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, by decide, by decide, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    have h0 : (0 : Nat) > 0 := h.2 ⟨0, 8⟩ (by simp)
    exact absurd h0 (by decide)
  · refine ⟨(⟨3_000_000, 60, [⟨1, 8⟩, ⟨1, 15⟩]⟩, 36_600_000), ?_, Or.inl ⟨?_, ?_⟩⟩
    · constructor
      · decide
      · intro d hd
        simp at hd
        rcases hd with rfl | rfl <;> decide
    · dsimp [art8MultiYearCandidates]
      decide
    · dsimp [art8MultiYearCandidates]
      decide

/-! ## 9. 第 9 条：败诉案件受理费分担与格式免责抗辩无效 -/

/-- 第 9 条规则：侵权人及其保险人败诉的，按各方对诉讼标的的利害关系决定负担数额；
保险人仅以保险合同约定其不承担案件受理费为由抗辩的，人民法院不予支持。 -/
@[legal_model] def litigationFeeDefenseRejected :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := family.source .enacted2025 9 "1"
       "道路交通事故损害赔偿案件中，侵权人及其保险人败诉的，人民法院应当根据各方对诉讼标的的利害关系决定各自负担的案件受理费数额；保险人仅以保险合同约定其不承担案件受理费为由抗辩的，人民法院不予支持。"
     methods := [.literal]
     conclusion := "侵权人及其保险人败诉时按利害关系分担案件受理费；保险人仅凭合同免责约定抗辩不承担的，不予支持。"
     scopeNote := "仅确立按利害关系分担及排除合同免责抗辩；具体分担比例由法院结合败诉标的额核定。"
     externalFacts := ["侵权人及其保险人是否败诉、保险人是否仅以合同约定不承担案件受理费抗辩。"] },
   fun lostByTortfeasorAndInsurer insurerReliesOnlyOnContractClause =>
     (lostByTortfeasorAndInsurer, lostByTortfeasorAndInsurer.and insurerReliesOnlyOnContractClause)⟩

theorem art9_fee_allocation_and_defense_iff (lost clauseOnly : FactStatus) :
    (litigationFeeDefenseRejected.expected lost clauseOnly).1 = .established ↔ lost = .established ∧
    ((litigationFeeDefenseRejected.expected lost clauseOnly).2 = .established ↔
      lost = .established ∧ clauseOnly = .established) := by
  cases lost <;> cases clauseOnly <;> decide

/-! ## 10. 第 10 条：三类公共基金已付费用防重复求偿与追偿合并审理 -/

/-- 第 10 条第 1 款明文列举的三类公共基金。 -/
@[legal_model, legal_non_action] inductive PublicFund where
  | basicMedicalInsurance
  | workInjuryInsurance
  | roadRescueFund
  deriving DecidableEq, Repr

/-- 第 10 条第 1 款明列的三类公共基金范围。 -/
@[legal_model] def coveredPublicFunds : LegalModel (List PublicFund) :=
  ⟨{ source := family.source .enacted2025 10 "1"
       "当事人就基本医疗保险基金、工伤保险基金已经支付的医疗费用和道路交通事故社会救助基金垫付的抢救费用、丧葬费用请求侵权人承担赔偿责任的，人民法院不予支持。"
     methods := [.literal]
     conclusion := "第10条第1款明确列明基本医疗保险基金、工伤保险基金与道路交通事故社会救助基金三类公共基金。"
     scopeNote := "仅列明本款明确指向的三类基金；商业医疗保险的代位求偿规则另依《保险法》核查。" },
   [.basicMedicalInsurance, .workInjuryInsurance, .roadRescueFund]⟩

/-- 第 10 条第 1 款三类公共基金原文词项映射（由 Lean 编译期证明无遗漏、无重复）。 -/
@[legal_model] def publicFundMapping : LegalModel.EnumerationMapping coveredPublicFunds :=
  { entries :=
      [ ("基本医疗保险基金", [.basicMedicalInsurance])
      , ("工伤保险基金", [.workInjuryInsurance])
      , ("道路交通事故社会救助基金", [.roadRescueFund]) ] }

/-- 第 10 条公共基金扣减与合并审理输入（金额单位：分）。 -/
@[legal_model] structure PublicFundDeductionInput where
  fund : PublicFund
  totalExpense : Nat
  fundPaidAmount : Nat
  agencyRequestsSubrogation : FactStatus
  joinableInSameAction : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条核算结果：当事人不得向侵权人重复主张的基金已付额、当事人剩余可直接求偿额、
机构追偿额，以及是否应当合并审理。 -/
@[legal_model] structure PublicFundDeductionResult where
  victimDuplicateClaimBarred : Nat
  victimRemainingDirectClaim : Nat
  agencySubrogationClaim : Nat
  shallJoinSubrogationAction : FactStatus
  deriving DecidableEq, Repr

/-- 第 10 条规则：对三类公共基金已支付的医疗费或已垫付的抢救/丧葬费，当事人请求侵权人重复赔偿的不予支持；
机构提出追偿且可合并审理的，应当合并审理。 -/
@[legal_model] def publicFundSubrogation :
    LegalModel (PublicFundDeductionInput → Option PublicFundDeductionResult) :=
  ⟨{ source := coveredPublicFunds.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 10 "2"
          "道路交通事故损害赔偿案件审理中，先行支付医疗费用的社会保险经办机构向侵权人提出追偿诉讼请求，或者垫付抢救费用、丧葬费用的道路交通事故社会救助基金管理机构向交通事故责任人提出追偿诉讼请求，可以合并审理的，人民法院应当合并审理。",
        .relatedProvision, "第10条第2款规定社保经办机构与路救基金管理机构追偿请求可合并审理时应当合并审理。"⟩,
       ⟨⟨⟨.registered "cn_03_001", "2020-05-28", 1216, "1"⟩,
          "机动车驾驶人发生交通事故后逃逸，该机动车参加强制保险的，由保险人在机动车强制保险责任限额范围内予以赔偿；机动车不明、该机动车未参加强制保险或者抢救费用超过机动车强制保险责任限额，需要支付被侵权人人身伤亡的抢救、丧葬等费用的，由道路交通事故社会救助基金垫付。道路交通事故社会救助基金垫付后，其管理机构有权向交通事故责任人追偿。"⟩,
        .companionNorm, "《民法典》第1216条确立路救基金垫付与追偿权。"⟩]
     conclusion := "基金已付部分禁止当事人重复向侵权人求偿，由经办或管理机构追偿；可合并审理的应当合并审理，实现损失填平守恒。"
     scopeNote := "若输入基金已付额大于总费用返回 none；多方按责返还路救基金时，各责任人分担比例依事故责任另核。"
     assumptions := ["要求 fundPaidAmount ≤ totalExpense。"]
     externalFacts := ["基金实际已支付或垫付金额、机构是否提出追偿诉请、程序上是否可以合并审理。"] },
   fun i =>
     if i.fundPaidAmount > i.totalExpense then none
     else
       some
         { victimDuplicateClaimBarred := i.fundPaidAmount
           victimRemainingDirectClaim := i.totalExpense - i.fundPaidAmount
           agencySubrogationClaim := i.fundPaidAmount
           shallJoinSubrogationAction := i.agencyRequestsSubrogation.and i.joinableInSameAction }⟩

/-- 第 10 条损失填平金额守恒全称定理：当事人可直诉余额与机构追偿额之和恒等于总费用（既无双重得利亦无赔付缺口）。 -/
theorem art10_loss_indemnity_conservation (i : PublicFundDeductionInput) (r : PublicFundDeductionResult)
    (h : publicFundSubrogation.expected i = some r) :
    r.victimRemainingDirectClaim + r.agencySubrogationClaim = i.totalExpense ∧
    r.victimDuplicateClaimBarred = i.fundPaidAmount := by
  unfold publicFundSubrogation at h
  dsimp at h
  split at h
  · cases h
  · injection h with hr
    subst hr
    constructor
    · dsimp
      omega
    · rfl

/-- 第 10 条：基金已付额超出总费用时 fail-closed 返回 none；三类基金均受覆盖。 -/
theorem art10_invalid_paid_and_funds_covered :
    publicFundSubrogation.expected ⟨.basicMedicalInsurance, 100, 101, .established, .established⟩ = none ∧
    coveredPublicFunds.expected.length = 3 := by
  decide

/-- 最高法典型案例 5 回放：路救基金垫付抢救费 43,900 元（总医疗抢救费设 100,000 元），
周某不得重复主张 43,900 元（可直诉余额 56,100 元），路救基金追偿 43,900 元应当合并审理，
按 80% / 20% 责任分别对应 35,120 元与 8,780 元。 -/
theorem art10_spc_case5_replay :
    publicFundSubrogation.expected ⟨.roadRescueFund, 10_000_000, 4_390_000, .established, .established⟩ =
      some ⟨4_390_000, 5_610_000, 4_390_000, .established⟩ ∧
    (4_390_000 * 80 / 100 = 3_512_000) ∧
    (4_390_000 * 20 / 100 = 878_000) ∧
    (3_512_000 + 878_000 = 4_390_000) := by
  decide

/-! ## 11. 第 11 条：非机动车商业三者险合并审理与先险后人顺位 -/

/-- 第 11 条非机动车商业三者险输入（金额单位：分）。 -/
@[legal_model] structure NonMotorInsuranceInput where
  insurerJoinedAsDefendant : FactStatus
  nonMotorVehicleSideLiability : FactStatus
  totalLoss : Nat
  commercialPolicyLimit : Nat
  deriving DecidableEq, Repr

/-- 第 11 条核算结果：是否应当合并审理、商业三者险赔付额与侵权人不足兜底额。 -/
@[legal_model] structure NonMotorInsuranceResult where
  shallConsolidate : FactStatus
  insurerPaid : Nat
  tortfeasorRemainder : Nat
  deriving DecidableEq, Repr

/-- 第 11 条规则：将承保非机动车商业三者险的保险人列为被告一并请求的，应当合并审理；
属于该非机动车一方责任的，先由商业三者险按合同赔付，不足部分由侵权人赔偿。 -/
@[legal_model] def nonMotorCommercialInsurance :
    LegalModel (NonMotorInsuranceInput → Option NonMotorInsuranceResult) :=
  ⟨{ source := family.source .enacted2025 11 "1"
       "当事人以侵权人为被告提起非机动车交通事故责任纠纷诉讼，同时将承保非机动车商业三者险的保险人列为被告并请求其承担赔偿责任的，人民法院应当合并审理。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨family.source .enacted2025 11 "2"
          "属于该非机动车一方责任，当事人主张由承保非机动车商业三者险的保险人按照保险合同约定予以赔偿、不足部分由侵权人赔偿的，人民法院应予支持。",
        .relatedProvision, "第11条第2款确立非机动车商业三者险先赔、不足由侵权人兜底的赔偿顺序。"⟩]
     conclusion := "当事人将非机动车商业三者险保险人列为被告的应当合并审理；属非机动车一方责任时，先按合同限额由保险人赔付，不足部分由侵权人承担。"
     scopeNote := "不属非机动车一方责任时返回 none；职务侵权由用人单位替代承担不足部分的，按《民法典》第1191条另核。"
     externalFacts := ["是否列保险人为被告并提出赔偿请求、是否属于该非机动车一方责任、商业三者险合同赔付限额。"] },
   fun i =>
     match i.nonMotorVehicleSideLiability with
     | .established =>
       let paid := min i.totalLoss i.commercialPolicyLimit
       some
         { shallConsolidate := i.insurerJoinedAsDefendant
           insurerPaid := paid
           tortfeasorRemainder := i.totalLoss - paid }
     | _ => none⟩

/-- 第 11 条金额守恒全称定理：非机动车商业三者险赔付与侵权人兜底之和恒等于总损失。 -/
theorem art11_conservation (i : NonMotorInsuranceInput) (r : NonMotorInsuranceResult)
    (h : nonMotorCommercialInsurance.expected i = some r) :
    r.insurerPaid + r.tortfeasorRemainder = i.totalLoss ∧
    r.insurerPaid ≤ i.commercialPolicyLimit := by
  unfold nonMotorCommercialInsurance at h
  dsimp at h
  cases hside : i.nonMotorVehicleSideLiability
  · rw [hside] at h
    injection h with hr
    subst hr
    dsimp
    exact ⟨by omega, Nat.min_le_right _ _⟩
  · rw [hside] at h; cases h
  · rw [hside] at h; cases h

/-- 最高法典型案例 6 回放：电动自行车职务侵权总损失 260,000 元，商业三者险限额 100,000 元，
合并审理下保险公司赔付 100,000 元，不足 160,000 元由用人单位/侵权方承担。 -/
theorem art11_spc_case6_replay :
    nonMotorCommercialInsurance.expected ⟨.established, .established, 26_000_000, 10_000_000⟩ =
      some ⟨.established, 10_000_000, 16_000_000⟩ ∧
    nonMotorCommercialInsurance.expected ⟨.established, .negated, 26_000_000, 10_000_000⟩ = none := by
  decide

/-! ## 12. 第 12 条第 2 款：2026-06-30 施行后的审级与再审时间效力边界 -/

/-- 第 12 条第 2 款个案时间效力输入：`asOfDay` 为审理核查基准日（YYYYMMDD），
`finalBeforeEffective` 表示是否已于 2026-06-30 前终审。 -/
@[legal_model] structure TemporalApplicabilityInput where
  asOfDay : CnLaw.Edition.Day
  finalBeforeEffective : Bool
  isRetrialOrSupervision : Bool
  deriving DecidableEq, Repr

/-- 第 12 条第 2 款规则：
- 2026-06-30 之前：尚未施行，不适用；
- 2026-06-30 起，施行后尚未终审的案件：适用本解释；
- 施行前已经终审、当事人申请再审或按审判监督程序决定再审的案件：不适用本解释。 -/
@[legal_model] def caseTemporalApplicability :
    LegalModel (TemporalApplicabilityInput → Bool) :=
  ⟨{ source := family.source .enacted2025 12 "2"
       "本解释施行后尚未终审的案件，适用本解释；本解释施行前已经终审，当事人申请再审或者按照审判监督程序决定再审的案件，不适用本解释。"
     methods := [.literal, .systematic]
     supporting := [⟨commencement.reading.source, .relatedProvision, "第12条第1款确定施行日期为2026年6月30日。"⟩]
     conclusion := "自2026年6月30日起，尚未终审的案件适用本解释；施行前已终审的案件即便进入申请再审或审判监督再审程序，亦不适用本解释。"
     scopeNote := "仅判定第12条第2款明示的时间效力适用开关，不替代案件管辖与实体要件审查。"
     externalFacts := ["案件审理日期、是否于2026年6月30日前已终审、是否属于申请再审或审判监督再审。"] },
   fun i =>
     i.asOfDay ≥ 20260630 && !i.finalBeforeEffective && !i.isRetrialOrSupervision⟩

/-- 第 12 条第 2 款临界日与再审排除定理：
- 2026-06-29（施行前一日）尚未终审：不适用；
- 2026-06-30（施行当日）尚未终审：适用；
- 2026-06-30 施行前已终审且申请再审/审判监督再审：不适用。 -/
theorem art12p2_boundaries :
    caseTemporalApplicability.expected ⟨20260629, false, false⟩ = false ∧
    caseTemporalApplicability.expected ⟨20260630, false, false⟩ = true ∧
    caseTemporalApplicability.expected ⟨20260630, true, true⟩ = false ∧
    caseTemporalApplicability.expected ⟨20260630, true, false⟩ = false := by
  decide

/-- 第 12 条第 2 款全称排除定理：凡施行前已经终审的案件，无论基准日为何，本解释均不适用。 -/
theorem art12p2_final_before_effective_never_applies (day : CnLaw.Edition.Day) (retrial : Bool) :
    caseTemporalApplicability.expected ⟨day, true, retrial⟩ = false := by
  simp [caseTemporalApplicability]

/-- 全 12 条法源条号锚点一致性核验：确保本模块每个核心法律模型精确绑定至《道交解释（二）》对应条号。 -/
theorem all_models_bind_exact_articles :
    leaseBorrowLiability.reading.source.provision.article = 1 ∧
    doorOpeningLiability.reading.source.provision.article = 2 ∧
    gratuitousRideReduction.reading.source.provision.article = 3 ∧
    faultFromTrafficReportAlone.reading.source.provision.article = 3 ∧
    expiredUnrevokedLicenseDefenseRejected.reading.source.provision.article = 4 ∧
    specialWorkVehicleLiability.reading.source.provision.article = 5 ∧
    overRetirementLostWages.reading.source.provision.article = 6 ∧
    disabilityAfterUnrelatedDeath.reading.source.provision.article = 7 ∧
    dependentAnnualCapArt8.reading.source.provision.article = 8 ∧
    litigationFeeDefenseRejected.reading.source.provision.article = 9 ∧
    coveredPublicFunds.reading.source.provision.article = 10 ∧
    nonMotorCommercialInsurance.reading.source.provision.article = 11 ∧
    commencement.reading.source.provision.article = 12 ∧
    caseTemporalApplicability.reading.source.provision.article = 12 := by
  decide

end CnLaw.Semantics.CivilCommercial.Tort.TrafficAccidentInterp2
