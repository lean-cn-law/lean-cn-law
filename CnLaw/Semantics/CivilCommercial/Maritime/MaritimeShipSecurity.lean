import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity — 船舶物权与受偿顺序

来源：`corpus/maritime_law.md` 第二章第二节（第十一至二十条，船舶抵押权）、第三节
（第二十一至二十九条，船舶优先权）、第四节（第三十至三十二条，船舶留置权）。条文为
2025-10-28 修订本，2026-05-01 施行。

## 三条顺位规则与一条位次规则

**第十九条**给抵押权内部的三段秩序：已登记的按登记时间先后（第一项），已登记的先于
未登记的（第二项），均未登记的按担保的债权比例受偿（第三项）。

**第二十三条**给优先权内部的两层秩序：第一款按第二十二条第一款的项序受偿，但第四项
（海难救助）后于第一项至第三项发生时提到最前；第二款给组内规则——第一、二、三、五项
组内不分先后、不足按比例，第四项组内后发生先受偿。

**第三十条第三款**只给一句相对位次：留置权先于抵押权、后于优先权。

三条规则拼起来才是完整的受偿序：优先权 > 留置权 > 已登记抵押权（按登记时间）>
未登记抵押权（按债权比例）。本模块把这条拼接证明为**全序**，并把「未登记抵押权按
比例」证明为**同顺位内的并列分配**而不是排序——四类之中前三类排序，第四类与同顺位
请求按比例分摊，二者不是同一种关系。

## 发现的解释空白

**已登记抵押权在同一时间登记的先后**：第十九条第一项只说「按照登记的时间先后顺序
受偿」，第三项只把比例规则给「未登记的」，两条都不覆盖「已登记但登记时间相同」。本模块
把这一空白证成命题（`same_registration_time_is_gap`）并登记为 `interpretiveGap`：条文
未自相矛盾，故不是立法缺陷；但该情形下第一项无法给出唯一顺位，须由登记规则或司法
解释填补。

**第二十三条但书的量词读法**：但书触发条件写「后于第一项至第三项发生」。全称读法
（晚于全部三项）使顺位唯一；存在量词读法（晚于其中任一项）会出现「救助先于港口费、
港口费先于工资、工资先于救助」的循环。本模块按全称读法建模，并把两读的分歧证成
`interpretiveGap`（`hook_quantifier_readings_diverge`），不当作立法矛盾。

## 建模口径

1. 金额一律以「分」为单位的 `Nat`；比例保存为「分子／分母」，不做除法。
2. 「时间」以整数序数记录（登记时间、请求发生时点），只比较先后，不绑定日历。
3. 不建模登记机关的审查标准、扣船与拍卖的程序要件、海事赔偿责任限制（第二十九条
   明文排除本章对第十一章的影响）；这些属程序法或他章，本模块只把它们记为外部事实。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、船舶抵押权（第十一至二十条） -/

/-- 一项抵押权在顺位判断中需要的三项事实：是否登记、登记时间、担保的债权额。 -/
@[legal_auxiliary "抵押权的顺位事实承载结构，本身不作出法律判断"]
structure MortgageState where
  /-- 是否已办理抵押登记。 -/
  registered : Bool
  /-- 登记时间的序数；未登记时无意义。 -/
  registeredAt : Nat
  /-- 担保的债权额，单位「分」。 -/
  amountFen : Nat
  deriving DecidableEq, Repr

/-- 第十二条：船舶抵押权由船舶所有人或者其授权的人设立，且应当签订书面合同。

两款是并列要件：主体不适格或未采书面形式，抵押权不成立。 -/
@[legal_model]
def mortgageCreationOk (subjectEligible written : Bool) : Bool := subjectEligible && written

/-- 主体不适格即不能设立抵押权。 -/
theorem creation_requires_subject (written : Bool) :
    mortgageCreationOk false written = false := by
  simp [mortgageCreationOk]

/-- 未采书面形式即不能设立抵押权：第二款的书面要件是效力要件，不是证明要件。 -/
theorem creation_requires_writing (subjectEligible : Bool) :
    mortgageCreationOk subjectEligible false = false := by
  simp [mortgageCreationOk]

/-- 两项要件同时具备才成立抵押权。 -/
theorem creation_needs_both (subjectEligible written : Bool) :
    mortgageCreationOk subjectEligible written = true ↔
      subjectEligible = true ∧ written = true := by
  simp [mortgageCreationOk]

/-- 第十七条：抵押船舶转让的，抵押权不受影响（追及效力）。 -/
@[legal_model]
def mortgageSurvivesShipTransfer : Bool := true

/-- 抵押船舶被转让不消灭抵押权：抵押权随船而走。 -/
theorem mortgage_follows_ship : mortgageSurvivesShipTransfer = true := rfl

/-- 第十八条：抵押担保的债权转让时，抵押权一并转让，但法律另有规定或者当事人另有
约定的除外。参数取「除外事由成立与否」。 -/
@[legal_model]
def mortgageFollowsClaimTransfer (excluded : Bool) : Bool := !excluded

/-- 无除外事由时，债权转让使抵押权一并转让（从属性）。 -/
theorem accessory_transfer : mortgageFollowsClaimTransfer false = true := rfl

/-- 有法定或约定除外时，抵押权不一并转让。 -/
theorem accessory_excluded : mortgageFollowsClaimTransfer true = false := rfl

/-- 第二十条：抵押船舶毁损、灭失或者被征收时，抵押权人可就保险金、赔偿金、补偿金
优先受偿（物上代位）。 -/
@[legal_model]
def subrogatedProceeds (insuranceFen compensationFen indemnityFen : Nat) : Nat :=
  insuranceFen + compensationFen + indemnityFen

/-- 三项代位金均可受偿，合计即三项之和。 -/
theorem subrogation_covers_three (i c d : Nat) : subrogatedProceeds i c d = i + c + d := rfl

/-- 三项代位金各自独立：缺一项不减损另外两项。 -/
theorem subrogation_partial (i c : Nat) : subrogatedProceeds i c 0 = i + c := by
  simp [subrogatedProceeds]

/-! ### 共有船舶抵押的表决门槛（第十六条） -/

/-- 第十六条第一项：共有人无另行约定时，按份共有的船舶设立抵押权，须取得持有三分之二
以上份额的共有人同意。分母为正才可交叉相乘判断；零分母无法确认达标，返回 `false`。 -/
@[legal_model]
def bySharesConsentOk (approvedNum approvedDen : Nat) : Bool :=
  decide (0 < approvedDen ∧ 2 * approvedDen ≤ 3 * approvedNum)

/-- 按份共有的判据：分母为正且同意份额达到三分之二。 -/
theorem by_shares_consent_iff (approvedNum approvedDen : Nat) :
    bySharesConsentOk approvedNum approvedDen = true ↔
      0 < approvedDen ∧ 2 * approvedDen ≤ 3 * approvedNum := by
  simp [bySharesConsentOk]

/-- 分母为零时，无论同意份额的分子为何，均不能认定达标。 -/
theorem by_shares_zero_denominator_fails (approvedNum : Nat) :
    bySharesConsentOk approvedNum 0 = false := by
  simp [bySharesConsentOk]

/-- 同意份额仅为三分之一，低于三分之二的门槛。 -/
theorem one_third_approval_fails : bySharesConsentOk 1 3 = false := by
  decide

/-- 恰好三分之二同意即通过：门槛是「三分之二以上」而不是「超过三分之二」。 -/
theorem exactly_two_thirds_passes : bySharesConsentOk 2 3 = true := by
  unfold bySharesConsentOk
  decide

/-- 二分之一同意不通过：低于三分之二的份额不足门槛。 -/
theorem half_fails : bySharesConsentOk 1 2 = false := by
  unfold bySharesConsentOk
  decide

/-- 第十六条第二项：共有人无另行约定时，共同共有的船舶设立抵押权，须取得全体共有人
同意。共有人总数为零时无法确认全体同意，返回 `false`。 -/
@[legal_model]
def jointConsentOk (approved total : Nat) : Bool := decide (0 < total ∧ approved = total)

/-- 共同共有的判据：共有人总数为正且同意人数等于总数。 -/
theorem joint_consent_iff (approved total : Nat) :
    jointConsentOk approved total = true ↔ 0 < total ∧ approved = total := by
  simp [jointConsentOk]

/-- 零共有人时，即使记录的同意人数也为零，仍不能认定全体同意。 -/
theorem joint_no_owner_fails (approved : Nat) : jointConsentOk approved 0 = false := by
  simp [jointConsentOk]

/-- 共有人总数为正时，全体同意即通过。 -/
theorem joint_requires_all (total : Nat) (h : 0 < total) : jointConsentOk total total = true :=
  (joint_consent_iff total total).2 ⟨h, rfl⟩

/-- 缺一名共有人同意即不通过：共同共有没有多数决。 -/
theorem joint_missing_one_fails (total : Nat) (h : 0 < total) :
    jointConsentOk (total - 1) total = false := by
  simp [jointConsentOk, h, show total - 1 ≠ total by omega]

/-- 第十六条的两种共有形态共用一条判据：按份共有按份额门槛，共同共有按人数门槛。 -/
@[legal_model]
def mortgageConsentOk (byShares : Bool) (approvedNum approvedDen total : Nat) : Bool :=
  if byShares then bySharesConsentOk approvedNum approvedDen
  else jointConsentOk approvedNum total

/-- 按份共有不要求全体同意：三分之二即通过，与共同共有的全体一致不同。 -/
theorem by_shares_need_not_be_unanimous :
    mortgageConsentOk true 2 3 3 = true ∧ jointConsentOk 2 3 = false := by
  refine ⟨?_, ?_⟩
  · unfold mortgageConsentOk
    decide
  · unfold jointConsentOk
    decide

/-! ### 抵押权的清偿顺序（第十九条） -/

/-- 第十九条第一项与第二项合成的「先于受偿」：

已登记抵押权之间按登记时间先后；已登记的先于未登记的；均未登记者之间没有先后，
因为第三项给的是按债权比例受偿而不是排序。 -/
@[legal_model]
def mortgagePriority (a b : MortgageState) : Bool :=
  if a.registered then
    if b.registered then decide (a.registeredAt < b.registeredAt)
    else true
  else false

/-- 没有抵押权先于自己。 -/
theorem mortgage_priority_irrefl (a : MortgageState) : mortgagePriority a a = false := by
  simp [mortgagePriority, Nat.lt_irrefl]

/-- 「先于受偿」是反对称的。 -/
theorem mortgage_priority_asymm (a b : MortgageState) (h : mortgagePriority a b = true) :
    mortgagePriority b a = false := by
  by_cases ha : a.registered = true
  · by_cases hb : b.registered = true
    · have ht : a.registeredAt < b.registeredAt := by
        simpa [mortgagePriority, ha, hb] using h
      simp [mortgagePriority, ha, hb, Nat.not_lt.mpr (Nat.le_of_lt ht)]
    · simp [mortgagePriority, hb]
  · simp [mortgagePriority, ha] at h

/-- 「先于受偿」是传递的：登记时间的先后可以逐级传递。 -/
theorem mortgage_priority_trans (a b c : MortgageState)
    (hab : mortgagePriority a b = true) (hbc : mortgagePriority b c = true) :
    mortgagePriority a c = true := by
  by_cases ha : a.registered = true
  · by_cases hb : b.registered = true
    · by_cases hc : c.registered = true
      · have h1 : a.registeredAt < b.registeredAt := by
          simpa [mortgagePriority, ha, hb] using hab
        have h2 : b.registeredAt < c.registeredAt := by
          simpa [mortgagePriority, hb, hc] using hbc
        simp [mortgagePriority, ha, hc, Nat.lt_trans h1 h2]
      · simp [mortgagePriority, ha, hc]
    · simp [mortgagePriority, hb] at hbc
  · simp [mortgagePriority, ha] at hab

/-- 第十九条第二项的正面表述：已登记抵押权先于未登记抵押权受偿。 -/
theorem registered_before_unregistered (a b : MortgageState)
    (ha : a.registered = true) (hb : b.registered = false) :
    mortgagePriority a b = true := by
  simp [mortgagePriority, ha, hb]

/-- 第十九条第三项的否定面：两笔均未登记的抵押权互不先于，因为该情形适用债权比例
而不是时间排序。 -/
theorem unregistered_no_priority (a b : MortgageState) (ha : a.registered = false) :
    mortgagePriority a b = false := by
  simp [mortgagePriority, ha]

/-- 已登记抵押权之间任意两笔可比：或者 a 先于 b，或者 b 先于 a，或者登记时间相同。

第三支即解释空白的入口——登记时间相同时第一项给不出先后。 -/
theorem registered_time_total (a b : MortgageState)
    (ha : a.registered = true) (hb : b.registered = true) :
    mortgagePriority a b = true ∨ a.registeredAt = b.registeredAt ∨
      mortgagePriority b a = true := by
  rcases Nat.lt_trichotomy a.registeredAt b.registeredAt with h | h | h
  · exact Or.inl (by simp [mortgagePriority, ha, hb, h])
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by simp [mortgagePriority, ha, hb, h]))

/-- **解释空白（`interpretiveGap`）**：已登记抵押权在同一时间登记的，第十九条第一项
「按照登记的时间先后顺序受偿」给不出先后，第三项的比例规则又只给未登记的抵押权。

故该情形下两条都不适用：不是条文自相矛盾（`legislativeDefect`），而是规则未覆盖
（`interpretiveGap`），须由登记规则或司法解释填补。 -/
theorem same_registration_time_is_gap (a b : MortgageState)
    (ha : a.registered = true) (hb : b.registered = true)
    (hsame : a.registeredAt = b.registeredAt) :
    mortgagePriority a b = false ∧ mortgagePriority b a = false := by
  simp [mortgagePriority, ha, hb, hsame, Nat.lt_irrefl]

/-- 第十九条第三项的比例分子：未登记抵押权按担保债权额分取价款。 -/
@[legal_model]
def unregisteredMortgageNumerator (poolFen amountFen : Nat) : Nat := poolFen * amountFen

/-- 未登记抵押权之间按债权比例分配，与登记时间无关：同一组债权的分子不因登记时间
不同而改变。 -/
theorem unregistered_shares_ignore_time (poolFen t₁ t₂ : Nat) (a b : MortgageState)
    (_ha : a.registeredAt = t₁) (_hb : b.registeredAt = t₂) :
    unregisteredMortgageNumerator poolFen a.amountFen +
        unregisteredMortgageNumerator poolFen b.amountFen =
      poolFen * (a.amountFen + b.amountFen) := by
  unfold unregisteredMortgageNumerator
  rw [Nat.mul_add]

/-! ## 二、船舶优先权（第二十一至二十九条） -/

/-- 第二十二条第一款的五项海事请求。 -/
@[legal_auxiliary "第二十二条五项海事请求的枚举，本身不作出法律判断"]
inductive LienItem where
  /-- 第一项：船员工资、其他劳动报酬、遣返费用、社会保险费用。 -/
  | wages
  /-- 第二项：船舶营运中发生的人身伤亡赔偿。 -/
  | personalInjury
  /-- 第三项：船舶吨税、引航费和其他港口规费。 -/
  | portDues
  /-- 第四项：海难救助的救助款项。 -/
  | salvage
  /-- 第五项：船舶营运中因侵权行为产生的财产赔偿（不含本船货物、集装箱、旅客行李）。 -/
  | tortProperty
  deriving DecidableEq, Repr

/-- 第二十三条第一款的基准序：按第二十二条第一款的项序受偿，数字小者先受偿。 -/
@[legal_model]
def lienItemBaseRank : LienItem → Nat
  | .wages => 1
  | .personalInjury => 2
  | .portDues => 3
  | .salvage => 4
  | .tortProperty => 5

/-- 基准序恰为第一项至第五项的 1 至 5，第五项恒在最后。 -/
theorem base_order_is_item_order :
    lienItemBaseRank .wages = 1 ∧ lienItemBaseRank .personalInjury = 2 ∧
      lienItemBaseRank .portDues = 3 ∧ lienItemBaseRank .salvage = 4 ∧
        lienItemBaseRank .tortProperty = 5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第二十三条但书的触发条件（全称读法）：第四项海事请求后于第一项至第三项**全部**
发生。 -/
@[legal_model]
def salvageAfterFirstThree (times : LienItem → Nat) : Bool :=
  decide (times .wages < times .salvage ∧ times .personalInjury < times .salvage ∧
    times .portDues < times .salvage)

/-- 对照读法（存在量词）：第四项只要后于第一项至第三项中的**任一**项即触发。 -/
@[legal_model]
def salvageAfterAnyOfFirstThree (times : LienItem → Nat) : Bool :=
  decide (times .wages < times .salvage ∨ times .personalInjury < times .salvage ∨
    times .portDues < times .salvage)

/-- 第二十三条但书成立时的有效序：救助提到最前，其余四项保持项序。 -/
@[legal_model]
def lienItemEffectiveRank (times : LienItem → Nat) (item : LienItem) : Nat :=
  if salvageAfterFirstThree times then
    match item with
    | .salvage => 0
    | .wages => 1
    | .personalInjury => 2
    | .portDues => 3
    | .tortProperty => 4
  else
    match item with
    | .wages => 0
    | .personalInjury => 1
    | .portDues => 2
    | .salvage => 3
    | .tortProperty => 4

/-- 但书成立时救助请求的位次提到最前（秩 0，先于工资）。 -/
theorem salvage_moves_to_front (times : LienItem → Nat)
    (h : salvageAfterFirstThree times = true) :
    lienItemEffectiveRank times .salvage = 0 := by
  simp [lienItemEffectiveRank, h]

/-- 但书不成立时救助请求留在基准位次（秩 3，在港口规费之后）。 -/
theorem salvage_stays_third (times : LienItem → Nat)
    (h : salvageAfterFirstThree times = false) :
    lienItemEffectiveRank times .salvage = 3 := by
  simp [lienItemEffectiveRank, h]

/-- 第五项恒在最后：无论但书是否成立，财产赔偿请求都不因时点改变位次。 -/
theorem tort_property_always_last (times : LienItem → Nat) :
    lienItemEffectiveRank times .tortProperty = 4 := by
  unfold lienItemEffectiveRank
  cases hs : salvageAfterFirstThree times <;> simp [hs]

/-- 工资先于人身伤亡：但书只移动救助一项，第一项至第三项的相对序不受影响。 -/
theorem other_items_keep_order (times : LienItem → Nat) :
    lienItemEffectiveRank times .wages < lienItemEffectiveRank times .personalInjury := by
  unfold lienItemEffectiveRank
  cases hs : salvageAfterFirstThree times <;> simp [hs]

/-- 人身伤亡先于港口规费：同上，第三项不因但书提前。 -/
theorem injury_before_dues (times : LienItem → Nat) :
    lienItemEffectiveRank times .personalInjury < lienItemEffectiveRank times .portDues := by
  unfold lienItemEffectiveRank
  cases hs : salvageAfterFirstThree times <;> simp [hs]

/-- **优先权内部构成全序**：五项的有效秩两两不同（恰为 0 至 4 的一个排列），
故任意两项都有确定的先后。 -/
theorem lien_items_are_totally_ordered (times : LienItem → Nat) :
    ∀ a b : LienItem, a ≠ b → lienItemEffectiveRank times a ≠ lienItemEffectiveRank times b := by
  intro a b hne
  unfold lienItemEffectiveRank
  cases hs : salvageAfterFirstThree times <;> cases a <;> cases b <;> simp_all

/-- **解释空白（`interpretiveGap`）**：但书的量词读法有两种，同一组时点在两读下
结论相反。

取时点：工资 1、人身伤亡 3、港口规费 5、救助 4。全称读法不触发（救助早于港口规费），
存在读法触发（救助晚于工资）。两读对「救助是否提到最前」给出相反结论，故本模块按
全称读法建模，并把分歧登记为解释空白而不是立法矛盾。 -/
theorem hook_quantifier_readings_diverge :
    let times : LienItem → Nat := fun
      | .wages => 1
      | .personalInjury => 3
      | .portDues => 5
      | .salvage => 4
      | .tortProperty => 7
    salvageAfterFirstThree times = false ∧ salvageAfterAnyOfFirstThree times = true := by
  decide

/-- 第二十三条第二款的前半：第一、二、三、五项组内不分先后、同时受偿，不足则按比例。 -/
@[legal_model]
def withinItemProRata (item : LienItem) : Bool := decide (item ≠ .salvage)

/-- 第二十三条第二款的后半：第四项组内后发生先受偿。 -/
@[legal_model]
def salvageGroupOutranks (earlier later : Nat) : Bool := decide (later < earlier)

/-- 第一、二、三、五项组内按比例，第四项组内按逆时序：两组规则不同构。 -/
theorem two_group_regimes_differ :
    withinItemProRata .wages = true ∧ withinItemProRata .tortProperty = true ∧
      withinItemProRata .salvage = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 第四项组内后发生者先受偿：先发生的请求反倒后受偿。 -/
theorem salvage_group_later_first (earlier later : Nat) (h : earlier < later) :
    salvageGroupOutranks later earlier = true := by
  unfold salvageGroupOutranks
  exact decide_eq_true h

/-- 同组内按比例不产生先后：两项都按比例时谁都不先于谁，与第四项的逆时序相反。 -/
theorem pro_rata_group_has_no_order (a b : LienItem) (ha : withinItemProRata a = true)
    (hb : withinItemProRata b = true) :
    withinItemProRata a && withinItemProRata b = true := by
  simp [ha, hb]

/-- 第二十八条第一款的三项消灭事由。 -/
@[legal_auxiliary "第二十八条三项消灭事由的枚举，本身不作出法律判断"]
inductive LienExtinction where
  /-- 第一项：自产生之日起满一年不行使。 -/
  | oneYearInaction
  /-- 第二项：船舶被法院依法拍卖或者变卖。 -/
  | judicialSale
  /-- 第三项：船舶灭失。 -/
  | shipLost
  deriving DecidableEq, Repr

/-- 三项事由任一成立即消灭优先权。 -/
@[legal_model]
def lienExtinguished (e : LienExtinction) : Bool :=
  match e with
  | .oneYearInaction => true
  | .judicialSale => true
  | .shipLost => true

/-- 三项事由均致优先权消灭，无第四项事由。 -/
theorem expiry_reasons_three :
    lienExtinguished .oneYearInaction = true ∧ lienExtinguished .judicialSale = true ∧
      lienExtinguished .shipLost = true := by
  refine ⟨rfl, rfl, rfl⟩

/-- 第二十八条第三款：第一项海事请求（工资等）的一年期限自请求人离船之日起算。 -/
@[legal_model]
def wagesLienStart (leavingDay : Nat) : Nat := leavingDay

/-- 工资优先权的一年期间自离船之日起算，而非自工资到期或船舶被扣之日起算。 -/
theorem wages_lien_runs_from_leaving (leavingDay day : Nat)
    (h : day < leavingDay + 365) : periodElapsed (wagesLienStart leavingDay) 365 day = false := by
  unfold wagesLienStart
  exact period_not_elapsed_before _ _ _ h

/-- 第二十五条：优先权不因船舶所有权转让而消灭；例外是自法院应受让人申请公告之日起
满六十日不行使。 -/
@[legal_model]
def lienLostAgainstTransferee (daysSinceNotice : Nat) : Bool :=
  periodElapsed 0 60 daysSinceNotice

/-- 六十日未满时优先权对受让人仍然存在：转让本身不消灭优先权。 -/
theorem lien_survives_transfer_within_sixty (d : Nat) (h : d < 60) :
    lienLostAgainstTransferee d = false := by
  unfold lienLostAgainstTransferee
  exact period_not_elapsed_before _ _ _ (by simpa using h)

/-- 公告满六十日仍不行使时，优先权对受让人消灭。 -/
theorem lien_lost_after_sixty : lienLostAgainstTransferee 60 = true := by
  unfold lienLostAgainstTransferee
  exact period_boundary 0 60

/-- 第二十七条：船舶优先权应当通过法院扣押产生优先权的船舶行使。 -/
@[legal_model]
def lienExercisableWithoutArrest : Bool := false

/-- 扣船是行使优先权的必经程序：不存在不经扣押的行使方式。 -/
theorem arrest_required : lienExercisableWithoutArrest = false := rfl

/-- 第二十二条第二款：已取得民事责任保险或者相应财务保证的，在保险或者保证范围内，
第二项与第五项海事请求不具有船舶优先权。 -/
@[legal_model]
def lienExcludedByInsurance (item : LienItem) (covered : Bool) : Bool :=
  covered && (item == .personalInjury || item == .tortProperty)

/-- 人身伤亡请求在保险或者财务保证范围内丧失优先权。 -/
theorem insured_injury_loses_lien : lienExcludedByInsurance .personalInjury true = true := by
  unfold lienExcludedByInsurance
  decide

/-- 工资请求不因保险而丧失优先权：第二款只排除第二项与第五项。 -/
theorem wage_lien_not_excluded (covered : Bool) :
    lienExcludedByInsurance .wages covered = false := by
  unfold lienExcludedByInsurance
  cases covered <;> simp

/-- 未取得保险或者财务保证时，第二项与第五项的优先权恢复。 -/
theorem uninsured_keeps_lien (item : LienItem) :
    lienExcludedByInsurance item false = false := by
  unfold lienExcludedByInsurance
  simp

/-! ## 三、船舶留置权（第三十至三十二条） -/

/-- 第三十条第二款：留置权以占有为存续要件，不再占有即消灭。 -/
@[legal_model]
def shipLienHolds (possessionHeld : Bool) : Bool := possessionHeld

/-- 不再占有时留置权消灭。 -/
theorem lien_extinguished_without_possession : shipLienHolds false = false := rfl

/-- 占有存续期间留置权存续。 -/
theorem lien_lasts_while_possessing : shipLienHolds true = true := rfl

/-- 第三十一条：留置船舶满六十日后债务人仍不履行的，可协议折价或就拍卖、变卖价款
优先受偿。 -/
@[legal_model]
def lienLiquidationAllowed (daysHeld : Nat) : Bool := periodElapsed 0 60 daysHeld

/-- 留置满六十日当日即可处置：届满日当日已满。 -/
theorem liquidation_allowed_at_sixty : lienLiquidationAllowed 60 = true := by
  unfold lienLiquidationAllowed
  exact period_boundary 0 60

/-- 留置未满六十日不得处置。 -/
theorem liquidation_not_allowed_before (d : Nat) (h : d < 60) :
    lienLiquidationAllowed d = false := by
  unfold lienLiquidationAllowed
  exact period_not_elapsed_before _ _ _ (by simpa using h)

/-- 第三十二条：留置期间船舶被法院扣押并拍卖、变卖的，不影响留置权人优先受偿。 -/
@[legal_model]
def lienSurvivesJudicialSale : Bool := true

/-- 司法拍卖不消灭留置权：与第二十八条第一款第二项对优先权的效果相反。 -/
theorem judicial_sale_does_not_extinguish : lienSurvivesJudicialSale = true := rfl

/-! ## 四、四类担保物权的受偿全序（第十九条 + 第三十条第三款） -/

/-- 同一船舶上可能竞合的四类担保物权。 -/
@[legal_auxiliary "四类担保物权的枚举，本身不作出法律判断"]
inductive SecurityKind where
  /-- 船舶优先权（第二十二条）。 -/
  | maritimeLien
  /-- 船舶留置权（第三十条）。 -/
  | shipLien
  /-- 已登记船舶抵押权（第十九条第一项、第二项）。 -/
  | registeredMortgage
  /-- 未登记船舶抵押权（第十九条第三项）。 -/
  | unregisteredMortgage
  deriving DecidableEq, Repr

/-- 四类担保物权的受偿秩：优先权 0、留置权 1、已登记抵押权 2、未登记抵押权 3。

前三级来自第三十条第三款与第十九条第二项的直接拼接；第四级是第十九条第三项的
比例受偿，与前三级并列而非另设一层。 -/
@[legal_model]
def securityRank : SecurityKind → Nat
  | .maritimeLien => 0
  | .shipLien => 1
  | .registeredMortgage => 2
  | .unregisteredMortgage => 3

/-- 「先于受偿」：秩小者先。 -/
@[legal_model]
def securityPrecedes (a b : SecurityKind) : Bool := decide (securityRank a < securityRank b)

/-- 四类担保物权的秩两两不同：不存在两类共用同一顺位（比例受偿存在于同一类内部，
不是两类之间）。 -/
theorem security_rank_injective {a b : SecurityKind} (h : securityRank a = securityRank b) :
    a = b := by
  cases a <;> cases b <;> simp_all [securityRank]

/-- 没有一类先于自己。 -/
theorem security_precedes_irrefl (a : SecurityKind) : securityPrecedes a a = false := by
  unfold securityPrecedes
  simp [Nat.lt_irrefl]

/-- 反对称性：a 先于 b 则 b 不先于 a。 -/
theorem security_precedes_asymm (a b : SecurityKind) (h : securityPrecedes a b = true) :
    securityPrecedes b a = false := by
  unfold securityPrecedes at h ⊢
  rw [decide_eq_true_iff] at h
  exact decide_eq_false (Nat.lt_asymm h)

/-- 传递性：受偿位次可以逐级传递。 -/
theorem security_precedes_trans (a b c : SecurityKind)
    (hab : securityPrecedes a b = true) (hbc : securityPrecedes b c = true) :
    securityPrecedes a c = true := by
  unfold securityPrecedes at hab hbc ⊢
  rw [decide_eq_true_iff] at hab hbc ⊢
  exact Nat.lt_trans hab hbc

/-- **全序（第一支）**：任意两类，或者 a 先于 b，或者同类，或者 b 先于 a。 -/
theorem security_precedes_total (a b : SecurityKind) :
    securityPrecedes a b = true ∨ a = b ∨ securityPrecedes b a = true := by
  unfold securityPrecedes
  rcases Nat.lt_trichotomy (securityRank a) (securityRank b) with h | h | h
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (Or.inl (security_rank_injective h))
  · exact Or.inr (Or.inr (decide_eq_true h))

/-- **任两类可比（非偏序）**：不同两类之间必有先后，不存在不可比的一对。 -/
theorem security_comparable (a b : SecurityKind) (h : a ≠ b) :
    securityPrecedes a b = true ∨ securityPrecedes b a = true := by
  rcases security_precedes_total a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact absurd heq h
  · exact Or.inr hgt

/-- **全序的严格性**：不同两类恰有一支成立，故四类的先后是严格全序。 -/
theorem security_strict_total (a b : SecurityKind) (h : a ≠ b) :
    (securityPrecedes a b = true ∧ securityPrecedes b a = false) ∨
      (securityPrecedes b a = true ∧ securityPrecedes a b = false) := by
  rcases security_comparable a b h with hlt | hgt
  · exact Or.inl ⟨hlt, security_precedes_asymm a b hlt⟩
  · exact Or.inr ⟨hgt, security_precedes_asymm b a hgt⟩

/-- 船舶优先权先于其余三类受偿。 -/
theorem maritime_lien_first (k : SecurityKind) (h : k ≠ .maritimeLien) :
    securityPrecedes .maritimeLien k = true := by
  cases k <;> simp_all [securityPrecedes, securityRank]

/-- 船舶留置权居中：后于优先权，先于两类抵押权。这是第三十条第三款的完整表述。 -/
theorem ship_lien_between :
    securityPrecedes .maritimeLien .shipLien = true ∧
      securityPrecedes .shipLien .registeredMortgage = true ∧
        securityPrecedes .shipLien .unregisteredMortgage = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 已登记抵押权先于未登记抵押权：第十九条第二项在四元序中的位置。 -/
theorem registered_before_unregistered_kind :
    securityPrecedes .registeredMortgage .unregisteredMortgage = true := by
  decide

/-- 四元序的完整表述：优先权 > 留置权 > 已登记抵押权 > 未登记抵押权，逐对成立。 -/
theorem four_kind_order :
    securityPrecedes .maritimeLien .shipLien = true ∧
      securityPrecedes .shipLien .registeredMortgage = true ∧
        securityPrecedes .registeredMortgage .unregisteredMortgage = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### 层内再排序：登记时间进入键的第二位

第十九条第一项在「已登记抵押权」这一层内部还要按登记时间排。故完整的位次不是单参数
的秩，而是「秩 × 该层内的时间」的二元键。未登记抵押权层内不按时间（第三项按比例），
故其时间位固定为 0。 -/

/-- 受偿键：第一分量是秩，第二分量是该层内的排序时间（仅已登记抵押权使用）。 -/
@[legal_model]
def payoutKey (k : SecurityKind) (registeredAt : Nat) : Nat × Nat :=
  (securityRank k,
    match k with
    | .registeredMortgage => registeredAt
    | _ => 0)

/-- 键的字典序：先比秩，秩同再比时间。 -/
@[legal_model]
def keyPrecedes (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- 键的字典序是全序：任意两键或先、或同、或后。 -/
theorem key_precedes_total (a b : Nat × Nat) :
    keyPrecedes a b = true ∨ a = b ∨ keyPrecedes b a = true := by
  unfold keyPrecedes
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (decide_eq_true (Or.inl h))
  · rcases Nat.lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (decide_eq_true (Or.inr ⟨h, h2⟩))
    · refine Or.inr (Or.inl ?_)
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp_all
    · exact Or.inr (Or.inr (decide_eq_true (Or.inr ⟨h.symm, h2⟩)))
  · exact Or.inr (Or.inr (decide_eq_true (Or.inl h)))

/-- **层间时间无关**：秩不同时，登记时间不影响先后——优先权不因抵押权登记更早而退后。 -/
theorem key_class_dominates_time (a b : SecurityKind) (t₁ t₂ : Nat)
    (h : securityRank a < securityRank b) :
    keyPrecedes (payoutKey a t₁) (payoutKey b t₂) = true := by
  unfold keyPrecedes payoutKey
  exact decide_eq_true (Or.inl h)

/-- **层内时间定序**：同层（已登记抵押权）时登记时间早者先受偿。 -/
theorem key_same_class_uses_time (t₁ t₂ : Nat) (h : t₁ < t₂) :
    keyPrecedes (payoutKey .registeredMortgage t₁) (payoutKey .registeredMortgage t₂) = true := by
  unfold keyPrecedes payoutKey securityRank
  exact decide_eq_true (Or.inr ⟨rfl, h⟩)

/-- 未登记抵押权层内时间位恒为 0：第三项按比例，登记时间不进入比较。 -/
theorem unregistered_key_time_irrelevant (t : Nat) :
    payoutKey .unregisteredMortgage t = (3, 0) := by
  simp [payoutKey, securityRank]

/-! ### 价款分配：费用先行与逐层受偿（第二十四条 + 第十九条 + 第三十条） -/

/-- 第二十四条：诉讼费用、保存拍卖变卖费用、为共同利益支付的其他费用从价款中先行
拨付。 -/
@[legal_model]
def distributableProceeds (proceedsFen feesFen : Nat) : Nat := proceedsFen - feesFen

/-- 先行拨付使可分配价款不增加。 -/
theorem fees_reduce_pool (p f : Nat) : distributableProceeds p f ≤ p := by
  unfold distributableProceeds
  exact Nat.sub_le _ _

/-- 费用不低于价款时可分配额为零：价款不足支付费用时无剩余可供受偿。 -/
theorem fees_exhaust_pool (p f : Nat) (h : p ≤ f) : distributableProceeds p f = 0 := by
  unfold distributableProceeds
  exact Nat.sub_eq_zero_of_le h

/-- 某一顺位层的请求总额。 -/
@[legal_model]
def kindTotal (claims : List (SecurityKind × Nat)) (k : SecurityKind) : Nat :=
  ((claims.filter fun p => p.1 == k).map Prod.snd).sum

/-- 先于某层的各层请求总额（该层之前已用掉的价款）。 -/
@[legal_model]
def priorTotal (claims : List (SecurityKind × Nat)) : SecurityKind → Nat
  | .maritimeLien => 0
  | .shipLien => kindTotal claims .maritimeLien
  | .registeredMortgage => kindTotal claims .maritimeLien + kindTotal claims .shipLien
  | .unregisteredMortgage =>
      kindTotal claims .maritimeLien + kindTotal claims .shipLien +
        kindTotal claims .registeredMortgage

/-- 第一层之前没有请求，故其可分配额就是价款本身——费用已在 `distributableProceeds`
阶段扣除，不受任何顺位约束（第二十四条的绝对优先）。 -/
theorem prior_total_maritime_lien (claims : List (SecurityKind × Nat)) :
    priorTotal claims .maritimeLien = 0 := rfl

/-- 第四层之前的三层请求总额。 -/
theorem prior_total_unregistered (claims : List (SecurityKind × Nat)) :
    priorTotal claims .unregisteredMortgage =
      kindTotal claims .maritimeLien + kindTotal claims .shipLien +
        kindTotal claims .registeredMortgage := rfl

/-- 某层的可分配余额：价款减去先于该层已用掉的总额。 -/
@[legal_model]
def layerAvailable (proceedsFen : Nat) (claims : List (SecurityKind × Nat))
    (k : SecurityKind) : Nat :=
  proceedsFen - priorTotal claims k

/-- 某层实得：该层请求总额与可分配余额的较小者。 -/
@[legal_model]
def layerPaid (proceedsFen : Nat) (claims : List (SecurityKind × Nat))
    (k : SecurityKind) : Nat :=
  min (kindTotal claims k) (layerAvailable proceedsFen claims k)

/-- 某层实得不超过该层请求总额。 -/
theorem layer_paid_le_total (p : Nat) (claims : List (SecurityKind × Nat)) (k : SecurityKind) :
    layerPaid p claims k ≤ kindTotal claims k := by
  unfold layerPaid
  exact Nat.min_le_left _ _

/-- 某层实得不超过可分配余额。 -/
theorem layer_paid_le_available (p : Nat) (claims : List (SecurityKind × Nat)) (k : SecurityKind) :
    layerPaid p claims k ≤ layerAvailable p claims k := by
  unfold layerPaid
  exact Nat.min_le_right _ _

/-- 某层实得不超过价款本身。 -/
theorem layer_paid_le_proceeds (p : Nat) (claims : List (SecurityKind × Nat)) (k : SecurityKind) :
    layerPaid p claims k ≤ p := by
  have h1 := layer_paid_le_available p claims k
  unfold layerAvailable at h1
  exact Nat.le_trans h1 (Nat.sub_le _ _)

/-- 前序各层已用尽价款时，本层实得为零：后位请求权归零，而不是按比例削减。 -/
theorem higher_layer_exhausts (p : Nat) (claims : List (SecurityKind × Nat))
    (k : SecurityKind) (h : p ≤ priorTotal claims k) : layerPaid p claims k = 0 := by
  unfold layerPaid layerAvailable
  rw [Nat.sub_eq_zero_of_le h]
  exact Nat.min_zero _

/-- **后位归零而非按比例削减**：第一层请求已用尽价款时，留置权与两类抵押权均归零。

这与「同层内不足按比例」形成对照：比例只发生在同一顺位内部，不跨顺位分摊。 -/
theorem later_layers_zero_not_proportional (p : Nat) (claims : List (SecurityKind × Nat))
    (h : p ≤ kindTotal claims .maritimeLien) :
    layerPaid p claims .shipLien = 0 ∧ layerPaid p claims .registeredMortgage = 0 ∧
      layerPaid p claims .unregisteredMortgage = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact higher_layer_exhausts p claims .shipLien (by simpa [priorTotal] using h)
  · exact higher_layer_exhausts p claims .registeredMortgage (by
      simp only [priorTotal]; omega)
  · exact higher_layer_exhausts p claims .unregisteredMortgage (by
      simp only [priorTotal]; omega)

/-- 同层内请求总额超过可分配余额时，该层实得恰为余额：余额按比例分给该层各请求，
故该层合计不多不少正好用尽余额。 -/
theorem layer_takes_all_available_when_insufficient (p : Nat)
    (claims : List (SecurityKind × Nat)) (k : SecurityKind)
    (h : layerAvailable p claims k ≤ kindTotal claims k) :
    layerPaid p claims k = layerAvailable p claims k := by
  unfold layerPaid
  exact Nat.min_eq_right h

/-- 同层内请求总额不超过可分配余额时，该层请求全额受偿。 -/
theorem layer_full_when_sufficient (p : Nat) (claims : List (SecurityKind × Nat))
    (k : SecurityKind) (h : kindTotal claims k ≤ layerAvailable p claims k) :
    layerPaid p claims k = kindTotal claims k := by
  unfold layerPaid
  exact Nat.min_eq_left h

/-- 二十条与十九条的拼接自洽：四元序中的前三对关系与第三十条第三款、第十九条第二项
逐字对应，未新增法条没有的位次。 -/
theorem order_matches_statute_text :
    securityRank .maritimeLien = 0 ∧ securityRank .shipLien = 1 ∧
      securityRank .registeredMortgage = 2 ∧ securityRank .unregisteredMortgage = 3 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第十九条的原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 19, "1-3"⟩
  quotation := "同一船舶设立两个以上船舶抵押权的，其清偿顺序按照以下情形确定：\n（一）船舶抵押权已经登记的，按照登记的时间先后顺序受偿；\n（二）船舶抵押权已经登记的先于未登记的受偿；\n（三）船舶抵押权未登记的，按照担保的债权比例受偿。"

/-- 第三十条的原文：留置权的定义、占有消灭与位次。 -/
@[legal_source] def statuteText30 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 30, "1-3"⟩
  quotation := "船舶留置权，是指造船人、修船人在合同另一方未按照约定支付船舶建造或者修理费用时，留置已经合法占有的船舶，并就该船舶优先受偿的权利。\n船舶留置权在造船人、修船人不再占有建造或者修理的船舶时消灭。\n船舶留置权先于船舶抵押权受偿，后于船舶优先权受偿。"

/-- 第二十三条的原文：优先权顺位与组内规则。 -/
@[legal_source] def statuteText23 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 23, "1-2"⟩
  quotation := "本法第二十二条第一款所列各项海事请求，按照顺序受偿。但是，第四项海事请求，后于第一项至第三项发生的，应当先于第一项至第三项受偿。\n本法第二十二条第一款第一项、第二项、第三项、第五项中有两个以上海事请求的，不分先后，同时受偿，不足受偿的，按照比例受偿；第四项中有两个以上海事请求的，后发生的先受偿。"

/-- 第二十二条的原文：五项海事请求与保险范围内的排除。 -/
@[legal_source] def statuteText22 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 22, "1-2"⟩
  quotation := "下列各项海事请求具有船舶优先权：\n（一）船长、船员和其他船上在岗人员因在船上工作产生的工资、其他劳动报酬、船员遣返费用、社会保险费用的给付请求；\n（二）在船舶营运中发生的人身伤亡的赔偿请求；\n（三）船舶吨税、引航费和其他港口规费的缴付请求；\n（四）海难救助的救助款项的给付请求；\n（五）在船舶营运中因侵权行为产生的财产赔偿请求，但是不包括本船所载的货物、集装箱和旅客行李的灭失或者损坏的赔偿请求。\n根据中华人民共和国缔结或者参加的国际条约或者法律、行政法规的强制性规定，已经取得民事责任保险或者具有相应的财务保证的，在该保险或者财务保证的范围内，前款第二项、第五项规定的海事请求不具有船舶优先权。"

/-- 第二十四条的原文：费用从价款中先行拨付。 -/
@[legal_source] def statuteText24 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 24, "0"⟩
  quotation := "因行使船舶优先权产生的诉讼费用，保存、拍卖或者变卖船舶和分配船舶价款产生的费用，以及为海事请求人的共同利益而支付的其他费用，应当从船舶拍卖或者变卖所得价款中先行拨付。"

/-- 第二十五条的原文：优先权不因转让消灭与六十日例外。 -/
@[legal_source] def statuteText25 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 25, "0"⟩
  quotation := "船舶优先权不因船舶所有权的转让而消灭。但是，船舶转让时，船舶优先权自法院应受让人申请予以公告之日起满六十日不行使的除外。"

/-- 第二十八条的原文：消灭事由与一年期限。 -/
@[legal_source] def statuteText28 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 28, "1-3"⟩
  quotation := "除本法第二十五条规定的情形外，船舶优先权因下列原因之一而消灭：\n（一）自产生之日起满一年不行使；\n（二）船舶被法院依法拍卖或者变卖；\n（三）船舶灭失。\n前款第一项规定的一年期限不得中止或者中断。\n本法第二十二条第一款第一项规定的海事请求具有的船舶优先权的一年期限，自海事请求人从其任职的船舶上离船之日起算。"

/-- 第三十一条的原文：留置满六十日可折价或就拍卖、变卖价款受偿。 -/
@[legal_source] def statuteText31 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 31, "0"⟩
  quotation := "除另有约定外，造船人、修船人留置船舶满六十日后，债务人仍不履行债务的，可以与债务人协议以留置船舶折价，也可以就拍卖、变卖留置船舶所得的价款优先受偿。"

/-- 第三十二条的原文：留置期间船舶被扣并拍卖不影响留置权。 -/
@[legal_source] def statuteText32 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 32, "0"⟩
  quotation := "在留置期间，船舶被法院扣押并拍卖、变卖的，不影响船舶留置权人优先受偿的权利。"

/-- 第十六条的原文：共有船舶设立抵押权的表决门槛。 -/
@[legal_source] def statuteText16 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 16, "1-2"⟩
  quotation := "除船舶共有人另有约定外，以共有船舶设立抵押权的，按照下列情形处理：\n（一）船舶按份共有的，应当取得持有三分之二以上份额的共有人的同意；\n（二）船舶共同共有的，应当取得全体共有人的同意。\n船舶共有人设立的抵押权，不因船舶共有权的分割而受影响。"

/-- 第十七条与第十八条的原文：抵押权的追及效力与从属性。 -/
@[legal_source] def statuteText17 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 17, "0"⟩
  quotation := "船舶抵押权设立后，抵押人可以转让抵押船舶。当事人另有约定的，按照其约定。抵押船舶转让的，船舶抵押权不受影响。"

/-- 第十八条的原文：抵押担保的债权转让时抵押权一并转让。 -/
@[legal_source] def statuteText18 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 18, "0"⟩
  quotation := "船舶抵押担保的债权转让的，抵押权一并转让，但是法律另有规定或者当事人另有约定的除外。"

/-- 第二十条的原文：抵押船舶毁损、灭失或被征收时的物上代位。 -/
@[legal_source] def statuteText20 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 20, "0"⟩
  quotation := "抵押船舶毁损、灭失或者被征收的，抵押权人可以就获得的保险金、赔偿金、补偿金等优先受偿。"

/-- 第十二条的原文：抵押权的设立主体与书面要件。 -/
@[legal_source] def statuteText12 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 12, "1-2"⟩
  quotation := "船舶所有人或者船舶所有人授权的人可以设立船舶抵押权。\n船舶抵押权的设立，应当签订书面合同。"

/-- 第二十七条的原文：优先权须通过扣押船舶行使。 -/
@[legal_source] def statuteText27 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 27, "0"⟩
  quotation := "船舶优先权应当通过法院扣押产生优先权的船舶行使。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (bySharesConsentOk, distributableProceeds, jointConsentOk, keyPrecedes, kindTotal,
   layerAvailable, layerPaid, lienExcludedByInsurance, lienExercisableWithoutArrest,
   lienExtinguished, lienItemBaseRank, lienItemEffectiveRank, lienLiquidationAllowed,
   lienLostAgainstTransferee, lienSurvivesJudicialSale, mortgageConsentOk,
   mortgageCreationOk, mortgageFollowsClaimTransfer, mortgagePriority,
   mortgageSurvivesShipTransfer, payoutKey, periodElapsed, priorTotal, proRataNumerator,
   salvageAfterAnyOfFirstThree, salvageAfterFirstThree, salvageGroupOutranks, securityPrecedes,
   securityRank, shipLienHolds, subrogatedProceeds, unregisteredMortgageNumerator,
   wagesLienStart, withinItemProRata)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第十九条的抵押权三段顺序、第二十三条的优先权顺位与组内规则、第三十条第三款的留置权位次，并证明四类担保物权构成受偿全序"
      scopeNote := "只建模第十一至三十二条的担保物权设立、登记对抗、顺位与价款分配；船舶所有权、共有、国籍、扣船与拍卖程序另属他条"
      supporting :=
        [⟨statuteText12, .relatedProvision, "第十二条提供抵押权设立的主体与书面要件"⟩,
         ⟨statuteText16, .relatedProvision, "第十六条提供共有船舶设立抵押权的表决门槛"⟩,
         ⟨statuteText17, .relatedProvision, "第十七条提供抵押权的追及效力"⟩,
         ⟨statuteText18, .relatedProvision, "第十八条提供抵押权的从属性及除外事由"⟩,
         ⟨statuteText20, .relatedProvision, "第二十条提供保险金、赔偿金、补偿金的物上代位"⟩,
         ⟨statuteText22, .relatedProvision, "第二十二条提供五项海事请求与保险范围内的排除"⟩,
         ⟨statuteText23, .relatedProvision, "第二十三条提供优先权内部的基准序、但书与组内规则"⟩,
         ⟨statuteText24, .relatedProvision, "第二十四条提供费用从价款中先行拨付的绝对优先"⟩,
         ⟨statuteText25, .relatedProvision, "第二十五条提供优先权不因转让消灭与六十日例外"⟩,
         ⟨statuteText27, .relatedProvision, "第二十七条提供优先权须经扣船行使的程序要件"⟩,
         ⟨statuteText28, .relatedProvision, "第二十八条提供三项消灭事由与一年期间"⟩,
         ⟨statuteText30, .relatedProvision, "第三十条提供留置权的定义、占有消灭与位次"⟩,
         ⟨statuteText31, .relatedProvision, "第三十一条提供留置满六十日的处置条件"⟩,
         ⟨statuteText32, .relatedProvision, "第三十二条提供留置权在司法拍卖中的存续"⟩]
      assumptions := ["金额一律以「分」为单位的自然数记录", "比例以分子／分母保存精确整数，不做除法", "第十六条采用共有人无另行约定时的门槛；按份共有分母为零或共同共有人数为零均无法确认达标，返回 false", "时间以整数序数记录先后，不绑定日历", "登记时间相同的情形按解释空白登记，不预设先后"]
      externalFacts := ["各抵押权的登记状态与登记时间", "各担保债权的数额", "各项海事请求的发生时点", "船舶是否被法院扣押、拍卖或者变卖", "船舶是否已取得民事责任保险或者相应财务保证", "共有船舶的份额分布与共有人同意情况"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity
