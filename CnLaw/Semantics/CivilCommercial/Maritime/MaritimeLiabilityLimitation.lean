import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation — 海事赔偿责任限制

来源：`corpus/maritime_law.md` 第十一章「海事赔偿责任限制」（第二百一十三条至第二百二十四条，
共 12 条），2025-10-28 修订本，2026-05-01 施行。本模块覆盖第十一章全部 12 条。

## 一、适格主体、第三人、保险人与失权（第二百一十三至二百一十五条、第二百一十八条）

1. **适格主体（第二百一十三条）**：船舶所有人、海难救助方可以限制赔偿责任；船舶承租人、
   船舶经营人和船舶管理人适用有关船舶所有人的规定。`eligibleSubject` 与
   `chartererOperatorManagerAsOwner` 分别记录两类主体。
2. **对所有人之行为、过错负责任的人员（第二百一十四条）**：请求向所有人、救助方之外的
   人员提出，所有人、救助方对该人员的行为、过错负有责任的，该人员本人也可以限制责任。
   `thirdPartyMayLimit` 把「不是所有人或者救助方」与「所有人对其行为、过错负责任」合取。
3. **保险人（第二百一十五条）**：被保险人可以限制责任的，对该海事赔偿请求承担责任的
   保险人享受相同的责任限制。`insurerSharesLimit` 随被保险人的可限制性。
4. **失权（第二百一十八条）**：损失因责任人故意或者明知可能造成损失而轻率地作为或者
   不作为造成的，责任人无权限制责任。`conductBarsLimitation` 以单个外部事实承载。

## 二、可限制请求的封闭列举与排除（第二百一十六条、第二百一十七条）

1. **四项可限制请求（第二百一十六条第一款）**：`LimitableClaim` 枚举四项，`limitableClaimList`
   为封闭清单，`every_limitable_claim_listed` 证明四项都在清单内，`limitable_claim_list_has_four`
   证明清单恰为四项。第二款「无论提出方式有何不同」对请求方式不设限制；
   `contractRewardExcluded` 记录第四项涉及责任人以合同约定支付报酬时不得援用限额的例外。
2. **六项排除（第二百一十七条）**：`ExcludedClaim` 枚举六项，`excludedClaimList` 为封闭清单，
   `excluded_claim_list_has_six` 与 `every_excluded_claim_listed` 证明其为六项封闭列举。
   `limitationApplies` 把「在第二百一十六条清单内」「属于第二百一十七条排除项」「落入
   第二百一十八条失权」三者合取判定，`exclusion_overrides_listing` 与
   `conduct_bar_overrides_listing` 证明排除与失权均优先于可限制清单。

## 三、第二百一十九条的分段吨位限额

1. **两套限额**：人身伤亡（第一项）与非人身伤亡（第二项）各有一套分段限额。以计算单位
   （SDR）整数记录；300 至 500 总吨为基数 500000 与 250000，超过 500 总吨的部分按四段
   累加（人身：1000、800、600、400；非人身：500、400、300、200）。
   `personalInjuryTonnageLimit` 与 `nonPersonalInjuryTonnageLimit` 以「超额吨位取 min 截段」
   的累加式写成，平台期、累加与斜率全部落在函数体内。
2. **2 倍关系**：`personal_is_twice_non_personal` 证明对任意吨位，人身伤亡限额恒为
   非人身伤亡限额的 2 倍（起点、四段斜率同时 2 倍，故全程保持）。
3. **单调与分段线性**：`personal_tonnage_monotone` 证明限额随总吨位单调不减；
   `personal_linear_within_second_tier` 证明 2000 至 30000 总吨段内
   `limit b = limit a + 800 * (b - a)`，即段内为线性递增。
   `cumulative_segments_not_flat_tier` 以 30000 总吨为例，证明把最高适用档单价乘以全吨位
   （800 × 30000 = 24,000,000）不等于累加值 24,400,000，跨段须逐段累加。
   `tonnage_limit_1500` 检验 1500 总吨：人身 1,500,000、非人身 750,000 计算单位。
4. **救助方、沿海与小型船舶（第二百一十九条第五项及其后三款）**：
   `salvorDeemedTonnage` 记录不以船舶进行救助作业或者在被救船舶上进行救助作业的救助方
   按 1500 总吨计算；`non_ship_salvor_uses_1500_ton_limit` 给出对应限额。
   `portFacilityClaimPriority` 记录第四项港口工程、港池、航道和助航设施损害请求对第二项
   其他请求的优先受偿。300 总吨以下船舶与沿海作业船舶的限额由国务院交通运输主管部门
   制定，属授权立法，不在本模块数值化。
5. **人身差额（第二百一十九条第三项）**：`personalInjuryShortfall limit claims = claims - limit`
   记录人身伤亡限额不足时的差额，`shortfall_zero_when_limit_covers` 证明限额充足时差额为 0，
   `shortfall_joins_property_fund` 证明限额不足时差额为正并与非人身伤亡请求并列受偿。

## 四、第二百二十条旅客限额及其与第一百一十五条的关系

`passengerAccidentLimit capacity = 175000 * capacity` 记录按船舶证书载客定额计算的旅客
人身伤亡每次事故限额（第二百二十条）；`art115PerPassengerLimitSdr` 复用
`MaritimePassengerCarriage.personalInjuryLimit`（0.01 SDR 口径的每名旅客 175000）
并换算回计算单位。`passenger_limits_relation` 证明
`passengerAccidentLimit n = art115PerPassengerLimitSdr * n`：
第一百一十五条是**每名旅客**的单项限额，第二百二十条是**同一事故的总额限额**，
以同一 175000 计算单位为基准，满员时二者数值相等（总额 = 每人限额 × 载客定额），
但适用对象与请求结构不同。前者在 `MaritimePassengerCarriage` 中，本模块不重复建。

## 五、第二百二十一条：三种读法并存，登记为 `interpretiveGap`

第二百二十一条规定第二百一十九条和第二百二十条的限额适用于「同一特定事故引起的……请求的
总额」，但同一事故同时产生旅客人身伤亡（第二百二十条，175000 × 载客定额）与船员、第三人
人身伤亡（第二百一十九条第一项，人身伤亡吨位限额）时，两笔限额如何适用于请求总额，条文
未明示。本模块并列建模三种读法：

- **相加**：`payableUnderAdd`，两笔限额相加后对全部请求总额封顶；
- **取高**：`payableUnderMax`，仅适用两笔限额中的较高者；
- **分别适用**：`payableUnderSeparate`，旅客请求从第二百二十条限额受偿，其他人员请求从
  第二百一十九条第一项限额受偿。

取 1500 总吨（人身伤亡限额 1,500,000）、载客定额 10 人（旅客限额 1,750,000），旅客请求
1,800,000、其他人员请求 1,450,000：`art221_three_readings_differ` 证明三种读法的受偿总额
分别为 3,250,000、1,750,000、3,200,000，两两不同。该口径分歧属解释空白（`interpretiveGap`），
登记为 `interpretiveGap`，不作立法缺陷处理。大型当事船舶无人类伤亡请求时如何并在总请求中
处理亦同受此空白影响，本模块以该反例固定分歧存在。

## 六、基金、禁止对财产行使权利与抵销（第二百二十二至二百二十四条）

1. **责任限制基金（第二百二十二条）**：`fundAmount limit interest = limit + interest`，即
   第二百一十九条、第二百二十条限额加自事故发生之日起至基金设立之日止的利息；
   `fund_exceeds_limit_with_interest` 证明利息为正时基金数额高于限额。
   `fundDeemedByAllResponsible` 记录「任一责任人设立的基金认定为由所有责任人设立」的拟制：
   一人设立即全体视为设立。
2. **保全解除（第二百二十三条）**：`propertyRightsBarred` 记录基金设立后请求人不得对
   责任人的任何财产行使权利；`securityReleased` 记录已采取保全或者已提交担保时的解除与退还。
   两者都以基金设立为触发条件。
3. **抵销与差额限额（第二百二十四条）**：`setOffBalance` 记录同一事故中双方请求的相互抵销
   余额（绝对差额）；`limitOnGrossClaim` 对未抵销的请求金额封顶作对照；`limitAfterSetOff`
   对抵销后的差额适用限额。`setoff_limit_applies_only_to_net_difference` 证明限额只适用于
   差额；`setoff_changes_amount_under_limit` 给出数值：限额 750,000、请求 900,000、
   反请求 300,000 时，对总额封顶为 750,000，对差额则仅 600,000。
4. **基金分配**：沿用 `MaritimeCore.proRataNumerator` 的分子守恒；
   `fund_distribution_numerators_conserve` 直接复用 `numerator_conserve`。

## 七、建模口径

1. 金额以计算单位（SDR）的整数记录（本章条文数额均为整数计算单位）；与
   `MaritimePassengerCarriage` 的 0.01 SDR 口径通过
   `art115PerPassengerLimitSdr`（除以 100）换算后比较。
2. 吨位函数的累加式对任意自然数总吨定义，`< 300` 总吨数值沿用 300 至 500 总吨的基数，
   仅作函数完备化；条文规定 300 总吨以下船舶及沿海作业船舶的限额由国务院交通运输主管
   部门制定，本模块不为其赋值。
3. 「故意或者明知可能造成损失而轻率」「对该人员的行为、过错负有责任」「同一特定事故」
   等事实要件以布尔项或者外部输入记录。
4. 第二百一十九条第三项的差额按 `Nat` 截断减法计算；差额在第二项数额中按比例受偿的
   分配沿用内核 `proRataNumerator`。
5. 第二百二十一条的三种读法并列建模，不选取其一为唯一解释；该条登记为解释空白。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
open CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage

/-! ## 一、条文覆盖与章数核算 -/

/-- 第十一章的条文数：十二条（第二百一十三至二百二十四条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 12

/-- 第十一章共十二条。 -/
theorem chapter_article_count : chapterArticleCount = 12 := rfl

/-- 条号是否落在本模块覆盖的第二百一十三至二百二十四条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (213 ≤ n ∧ n ≤ 224)

/-- 边界：第二百一十三条在覆盖内。 -/
theorem article_213_covered : coveredArticle 213 = true := by decide

/-- 边界：第二百二十四条在覆盖内。 -/
theorem article_224_covered : coveredArticle 224 = true := by decide

/-- 边界：第二百一十二条不在覆盖内。 -/
theorem article_212_excluded : coveredArticle 212 = false := by decide

/-! ## 二、适格主体、第三人、保险人与失权（第二百一十三至二百一十五条、第二百一十八条） -/

/-- 第二百一十三条第一款：船舶所有人、海难救助方可以依照本章规定限制赔偿责任。 -/
@[legal_model]
def eligibleSubject (shipowner salvor : Bool) : Bool :=
  shipowner || salvor

/-- 船舶所有人或者海难救助方均为适格主体；二者皆非时不适格。 -/
theorem owner_or_salvor_may_limit :
    eligibleSubject true true = true ∧ eligibleSubject true false = true ∧
      eligibleSubject false true = true ∧ eligibleSubject false false = false := by
  decide

/-- 第二百一十三条第二款：船舶承租人、船舶经营人和船舶管理人适用本章有关船舶所有人的规定。 -/
@[legal_model]
def chartererOperatorManagerAsOwner (charterer operator manager : Bool) : Bool :=
  charterer || operator || manager

/-- 承租人、经营人、管理人均按船舶所有人对待；三者皆非时不适用。 -/
theorem charterer_operator_manager_treated_as_owner :
    chartererOperatorManagerAsOwner true false false = true ∧
      chartererOperatorManagerAsOwner false true false = true ∧
      chartererOperatorManagerAsOwner false false true = true ∧
      chartererOperatorManagerAsOwner false false false = false := by
  decide

/-- 第二百一十四条：请求向所有人、救助方之外的人员提出，且所有人、救助方对该人员的
    行为、过错负有责任的，该人员可以限制赔偿责任。 -/
@[legal_model]
def thirdPartyMayLimit (notOwnerOrSalvor ownerLiableForThatPerson : Bool) : Bool :=
  notOwnerOrSalvor && ownerLiableForThatPerson

/-- 第三人限制责任以所有人对其行为、过错负责任为条件；不具备该条件时不得限制。 -/
theorem third_party_may_limit_when_owner_liable :
    thirdPartyMayLimit true true = true ∧ thirdPartyMayLimit true false = false := by
  decide

/-- 第二百一十五条：被保险人可以限制责任的，对该海事赔偿请求承担责任的保险人享受相同的
    赔偿责任限制。 -/
@[legal_model]
def insurerSharesLimit (insuredMayLimit : Bool) : Bool :=
  insuredMayLimit

/-- 保险人的限额资格与被保险人的可限制性一致。 -/
theorem insurer_shares_insured_limit :
    insurerSharesLimit true = true ∧ insurerSharesLimit false = false := by
  decide

/-- 第二百一十八条：损失因责任人故意或者明知可能造成损失而轻率地作为或者不作为造成的，
    责任人无权限制赔偿责任。 -/
@[legal_model]
def conductBarsLimitation (intentOrReckless : Bool) : Bool :=
  intentOrReckless

/-- 故意或者明知可能造成损失而轻率的作为、不作为导致失权；一般过失仍可限制。 -/
theorem intentional_or_reckless_bars_limitation :
    conductBarsLimitation true = true ∧ conductBarsLimitation false = false := by
  decide

/-! ## 三、第二百一十六条：可限制海事赔偿请求的封闭列举 -/

/-- 第二百一十六条第一款四项海事赔偿请求类别的枚举载体。 -/
@[legal_auxiliary "第二百一十六条第一款四项请求类别的枚举载体，本身不作出法律判断"]
inductive LimitableClaim where
  /-- 第一项：船上发生或者与船舶营运、救助作业直接相关的人身伤亡、财产灭失损坏
      （含港口工程、港池、航道和助航设施损坏）及相应损失。 -/
  | personalInjuryOrPropertyLoss
  /-- 第二项：海上货物运输因迟延交付或者旅客及其行李运输因迟延到达造成的损失。 -/
  | delayLoss
  /-- 第三项：与船舶营运或者救助作业直接相关、侵犯非合同权利造成其他损失。 -/
  | nonContractualLoss
  /-- 第四项：责任人以外的其他人为避免或者减少可限制损失而采取措施的赔偿请求及
      由此造成的进一步损失。 -/
  | lossPreventionMeasures
  deriving DecidableEq, Repr

/-- 第二百一十六条第一款的封闭列举：四项。 -/
@[legal_model]
def limitableClaimList : List LimitableClaim :=
  [.personalInjuryOrPropertyLoss, .delayLoss, .nonContractualLoss, .lossPreventionMeasures]

/-- 清单恰为四项。 -/
theorem limitable_claim_list_has_four : limitableClaimList.length = 4 := rfl

/-- 四项请求类别穷尽第二百一十六条第一款的列举。 -/
theorem every_limitable_claim_listed (c : LimitableClaim) : c ∈ limitableClaimList := by
  cases c <;> decide

/-- 任一请求类别是否属于第二百一十六条第一款的清单。 -/
@[legal_model]
def claimKindListed (c : LimitableClaim) : Bool :=
  decide (c ∈ limitableClaimList)

/-- 第二百一十六条第二款：第四项涉及责任人以合同约定支付报酬的，不得援用本条的
    责任限制规定。 -/
@[legal_model]
def contractRewardExcluded (lossPreventionItem contractedReward : Bool) : Bool :=
  lossPreventionItem && contractedReward

/-- 第四项涉及合同约定支付报酬的，不得援用限额。 -/
theorem prevention_item_contracted_reward_excluded :
    contractRewardExcluded true true = true := by
  decide

/-- 第四项不涉及合同约定支付报酬的，仍可限制责任。 -/
theorem prevention_item_without_contracted_reward :
    contractRewardExcluded true false = false := by
  decide

/-! ## 四、第二百一十七条：六项排除情形 -/

/-- 第二百一十七条六项排除情形的枚举载体。 -/
@[legal_auxiliary "第二百一十七条六项排除情形的枚举载体，本身不作出法律判断"]
inductive ExcludedClaim where
  /-- 第一项：对救助款项或者共同海损分摊的请求。 -/
  | salvageOrGeneralAverage
  /-- 第二项：第十二章第二节规定的船舶油类污染损害责任赔偿请求。 -/
  | oilPollution
  /-- 第三项：沉没、遇难、搁浅或者被弃船舶及船上物件、货物的打捞、清除、拆毁
      或者无害化费用请求。 -/
  | wreckRemoval
  /-- 第四项：国际核能损害责任限制公约规定的核能损害赔偿请求。 -/
  | nuclearConvention
  /-- 第五项：核动力船舶造成的核能损害赔偿请求。 -/
  | nuclearShip
  /-- 第六项：受雇人赔偿请求，依照相关法律所有人、救助方无权限制或者相关法律规定了
      高于本章的限额。 -/
  | employeeHigherRights
  deriving DecidableEq, Repr

/-- 第二百一十七条的封闭列举：六项。 -/
@[legal_model]
def excludedClaimList : List ExcludedClaim :=
  [.salvageOrGeneralAverage, .oilPollution, .wreckRemoval, .nuclearConvention,
    .nuclearShip, .employeeHigherRights]

/-- 排除清单恰为六项。 -/
theorem excluded_claim_list_has_six : excludedClaimList.length = 6 := rfl

/-- 六项排除情形穷尽第二百一十七条的列举。 -/
theorem every_excluded_claim_listed (c : ExcludedClaim) : c ∈ excludedClaimList := by
  cases c <;> decide

/-- 第二百一十六条、第二百一十七条、第二百一十八条的适用关系：列举在清单内、不属于
    排除项、未落入失权，三者同时成立时才适用责任限制。 -/
@[legal_model]
def limitationApplies (listed excluded barred : Bool) : Bool :=
  listed && !excluded && !barred

/-- 排除项优先于可限制清单：即使是第二百一十六条列举的请求，属于第二百一十七条排除项时
    也不适用责任限制。 -/
theorem exclusion_overrides_listing :
    limitationApplies true true false = false ∧ limitationApplies true false false = true := by
  decide

/-- 失权优先于可限制清单：故意或者轻率行为使责任人丧失限制资格。 -/
theorem conduct_bar_overrides_listing :
    limitationApplies true false true = false := by
  decide

/-! ## 五、第二百一十九条：分段吨位限额 -/

/-- 第二百一十九条第一项第 1 目：300 至 500 总吨船舶的人身伤亡赔偿限额基数
    （500000 计算单位）。 -/
@[legal_model]
def basePersonalInjuryLimit : Nat := 500000

/-- 第二百一十九条第二项第 1 目：300 至 500 总吨船舶的非人身伤亡赔偿限额基数
    （250000 计算单位）。 -/
@[legal_model]
def baseNonPersonalInjuryLimit : Nat := 250000

/-- 第二百一十九条第一项：人身伤亡的吨位分段限额（计算单位）。
    500 总吨以下为基数；超过 500 总吨的部分按四段累加：501 至 2000 每总吨 1000，
    2001 至 30000 每总吨 800，30001 至 70000 每总吨 600，超过 70000 每总吨 400。 -/
@[legal_model]
def personalInjuryTonnageLimit (tons : Nat) : Nat :=
  500000 + 1000 * min (tons - 500) 1500 + 800 * min (tons - 2000) 28000 +
    600 * min (tons - 30000) 40000 + 400 * (tons - 70000)

/-- 第二百一十九条第二项：非人身伤亡的吨位分段限额（计算单位）。
    500 总吨以下为基数；超过 500 总吨的部分按四段累加：501 至 2000 每总吨 500，
    2001 至 30000 每总吨 400，30001 至 70000 每总吨 300，超过 70000 每总吨 200。 -/
@[legal_model]
def nonPersonalInjuryTonnageLimit (tons : Nat) : Nat :=
  250000 + 500 * min (tons - 500) 1500 + 400 * min (tons - 2000) 28000 +
    300 * min (tons - 30000) 40000 + 200 * (tons - 70000)

/-- 两套限额的基数分别为 500000 与 250000 计算单位。 -/
theorem base_limits_values :
    basePersonalInjuryLimit = 500000 ∧ baseNonPersonalInjuryLimit = 250000 := by
  decide

/-- 300 总吨处在 300 至 500 总吨的基数额度内：人身 500000、非人身 250000。 -/
theorem tonnage_limit_300_base :
    personalInjuryTonnageLimit 300 = 500000 ∧
      nonPersonalInjuryTonnageLimit 300 = 250000 := by
  decide

/-- 1500 总吨的检验：人身伤亡 1,500,000、非人身伤亡 750,000 计算单位。 -/
theorem tonnage_limit_1500 :
    personalInjuryTonnageLimit 1500 = 1500000 ∧
      nonPersonalInjuryTonnageLimit 1500 = 750000 := by
  decide

/-- 2000 总吨（第一段末尾）：人身 2,000,000、非人身 1,000,000 计算单位。 -/
theorem tonnage_limit_2000 :
    personalInjuryTonnageLimit 2000 = 2000000 ∧
      nonPersonalInjuryTonnageLimit 2000 = 1000000 := by
  decide

/-- 2001 总吨（跨入第二段）：人身 2,000,800、非人身 1,000,400 计算单位。 -/
theorem tonnage_limit_2001 :
    personalInjuryTonnageLimit 2001 = 2000800 ∧
      nonPersonalInjuryTonnageLimit 2001 = 1000400 := by
  decide

/-- 30000 总吨（第二段末尾）：人身 24,400,000、非人身 12,200,000 计算单位。 -/
theorem tonnage_limit_30000 :
    personalInjuryTonnageLimit 30000 = 24400000 ∧
      nonPersonalInjuryTonnageLimit 30000 = 12200000 := by
  decide

/-- 70000 总吨（第三段末尾）：人身 48,400,000、非人身 24,200,000 计算单位。 -/
theorem tonnage_limit_70000 :
    personalInjuryTonnageLimit 70000 = 48400000 ∧
      nonPersonalInjuryTonnageLimit 70000 = 24200000 := by
  decide

/-- **2 倍关系**：对任意总吨位，人身伤亡的赔偿限额恒为非人身伤亡赔偿限额的 2 倍。
    基数 500000 = 2 × 250000，四段斜率 1000/500、800/400、600/300、400/200 也同时
    为 2 倍，因而全程保持。 -/
theorem personal_is_twice_non_personal (tons : Nat) :
    personalInjuryTonnageLimit tons = 2 * nonPersonalInjuryTonnageLimit tons := by
  unfold personalInjuryTonnageLimit nonPersonalInjuryTonnageLimit
  omega

/-- 算术引理：分段累加式的每一段「超过起算吨位的部分」随总吨位单调不减。 -/
@[legal_auxiliary "吨位分档中超过起算吨位部分随吨位单调不减的算术引理"]
theorem min_excess_monotone {a b start span : Nat} (h : a ≤ b) :
    min (a - start) span ≤ min (b - start) span := by
  have hsub : a - start ≤ b - start := by omega
  rcases Nat.le_total (a - start) span with ha | ha
  · rw [Nat.min_eq_left ha]
    rcases Nat.le_total (b - start) span with hb | hb
    · rw [Nat.min_eq_left hb]
      exact hsub
    · rw [Nat.min_eq_right hb]
      exact ha
  · rw [Nat.min_eq_right ha]
    have hb : span ≤ b - start := Nat.le_trans ha hsub
    rw [Nat.min_eq_right hb]
    omega

/-- 人身伤亡吨位限额随总吨位单调不减（吨位越高限额越高）。 -/
theorem personal_tonnage_monotone {a b : Nat} (h : a ≤ b) :
    personalInjuryTonnageLimit a ≤ personalInjuryTonnageLimit b := by
  unfold personalInjuryTonnageLimit
  have hm1 : min (a - 500) 1500 ≤ min (b - 500) 1500 := min_excess_monotone h
  have hm2 : min (a - 2000) 28000 ≤ min (b - 2000) 28000 := min_excess_monotone h
  have hm3 : min (a - 30000) 40000 ≤ min (b - 30000) 40000 := min_excess_monotone h
  have hm4 : a - 70000 ≤ b - 70000 := by omega
  have g1 : 500000 + 1000 * min (a - 500) 1500 ≤
      500000 + 1000 * min (b - 500) 1500 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 1000 hm1) 500000
  have g2 := Nat.add_le_add g1 (Nat.mul_le_mul_left 800 hm2)
  have g3 := Nat.add_le_add g2 (Nat.mul_le_mul_left 600 hm3)
  exact Nat.add_le_add g3 (Nat.mul_le_mul_left 400 hm4)

/-- 非人身伤亡吨位限额随总吨位单调不减：由 2 倍关系从人身限额的单调性推出。 -/
theorem non_personal_tonnage_monotone {a b : Nat} (h : a ≤ b) :
    nonPersonalInjuryTonnageLimit a ≤ nonPersonalInjuryTonnageLimit b := by
  have hp : personalInjuryTonnageLimit a ≤ personalInjuryTonnageLimit b :=
    personal_tonnage_monotone h
  have ha := personal_is_twice_non_personal a
  have hb := personal_is_twice_non_personal b
  omega

/-- **跨段须累加**：30000 总吨时，把最高适用档的单价 800 直接乘以全吨位得到
    24,000,000，不等于逐段累加所得 24,400,000。 -/
theorem cumulative_segments_not_flat_tier :
    personalInjuryTonnageLimit 30000 = 24400000 ∧
      800 * 30000 = 24000000 ∧
      personalInjuryTonnageLimit 30000 ≠ 800 * 30000 := by
  decide

/-- **分段线性递增**：在 2000 至 30000 总吨（第二段）内，限额是斜率为 800 的线性函数：
    `limit b = limit a + 800 * (b - a)`。 -/
theorem personal_linear_within_second_tier {a b : Nat}
    (ha : 2000 ≤ a) (hb : b ≤ 30000) (hab : a ≤ b) :
    personalInjuryTonnageLimit b =
      personalInjuryTonnageLimit a + 800 * (b - a) := by
  have hab30 : a ≤ 30000 := Nat.le_trans hab hb
  have h1a : min (a - 500) 1500 = 1500 := by
    rw [Nat.min_eq_right (by omega)]
  have h1b : min (b - 500) 1500 = 1500 := by
    rw [Nat.min_eq_right (by omega)]
  have h2a : min (a - 2000) 28000 = a - 2000 := by
    rw [Nat.min_eq_left (by omega)]
  have h2b : min (b - 2000) 28000 = b - 2000 := by
    rw [Nat.min_eq_left (by omega)]
  have h3a : min (a - 30000) 40000 = 0 := by
    have h0 : a - 30000 = 0 := Nat.sub_eq_zero_of_le hab30
    rw [h0]
    decide
  have h3b : min (b - 30000) 40000 = 0 := by
    have h0 : b - 30000 = 0 := Nat.sub_eq_zero_of_le hb
    rw [h0]
    decide
  have h4a : a - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h4b : b - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  unfold personalInjuryTonnageLimit
  rw [h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b]
  omega

/-- **各档闭式**：人身伤亡限额逐段累加后的闭式表达；每段常数项即前面各档累加之和。 -/
theorem personal_limit_formula_to_500 (n : Nat) (h : n ≤ 500) :
    personalInjuryTonnageLimit n = 500000 := by
  unfold personalInjuryTonnageLimit
  have h1 : n - 500 = 0 := Nat.sub_eq_zero_of_le h
  have h2 : n - 2000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h3 : n - 30000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h1, h2, h3, h4]
  simp

/-- 500 至 2000 总吨段闭式：基数 500000 加超出 500 部分每吨 1000。 -/
theorem personal_limit_formula_500_to_2000 (n : Nat) (h1 : 500 ≤ n) (h2 : n ≤ 2000) :
    personalInjuryTonnageLimit n = 500000 + 1000 * (n - 500) := by
  unfold personalInjuryTonnageLimit
  rw [Nat.min_eq_left (by omega : n - 500 ≤ 1500)]
  have h3 : n - 2000 = 0 := Nat.sub_eq_zero_of_le h2
  have h4 : n - 30000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h5 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h3, h4, h5]
  simp

/-- 2000 至 30000 总吨段闭式：第一档已全额累加为 2,000,000，本档每吨 800。 -/
theorem personal_limit_formula_2000_to_30000 (n : Nat) (h1 : 2000 ≤ n) (h2 : n ≤ 30000) :
    personalInjuryTonnageLimit n = 2000000 + 800 * (n - 2000) := by
  unfold personalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_left (by omega : n - 2000 ≤ 28000)]
  have h3 : n - 30000 = 0 := Nat.sub_eq_zero_of_le h2
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h3, h4]
  omega

/-- 30000 至 70000 总吨段闭式：前两档已全额累加为 24,400,000，本档每吨 600。 -/
theorem personal_limit_formula_30000_to_70000 (n : Nat) (h1 : 30000 ≤ n) (h2 : n ≤ 70000) :
    personalInjuryTonnageLimit n = 24400000 + 600 * (n - 30000) := by
  unfold personalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_right (by omega : 28000 ≤ n - 2000),
    Nat.min_eq_left (by omega : n - 30000 ≤ 40000)]
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le h2
  rw [h4]
  omega

/-- 70000 总吨以上闭式：前三档已全额累加为 48,400,000，本档每吨 400。 -/
theorem personal_limit_formula_above_70000 (n : Nat) (h : 70000 ≤ n) :
    personalInjuryTonnageLimit n = 48400000 + 400 * (n - 70000) := by
  unfold personalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_right (by omega : 28000 ≤ n - 2000),
    Nat.min_eq_right (by omega : 40000 ≤ n - 30000)]

/-- **70000 总吨以上人身限额的精确一吨差分（任意 n ≥ 70000）**：
    `n + 1` 相对 `n` 恰增 400，直接在实际函数上证明。 -/
theorem personal_exact_increment_above_70000 (n : Nat) (h : 70000 ≤ n) :
    personalInjuryTonnageLimit (n + 1) = personalInjuryTonnageLimit n + 400 := by
  rw [personal_limit_formula_above_70000 n h,
    personal_limit_formula_above_70000 (n + 1) (by omega)]
  omega

/-- 500 总吨以下（含 500）人身限额为基数 500000，不随吨位增加。 -/
theorem personal_exact_increment_below_500 (n : Nat) (h : n < 500) :
    personalInjuryTonnageLimit (n + 1) = personalInjuryTonnageLimit n := by
  rw [personal_limit_formula_to_500 (n + 1) (by omega), personal_limit_formula_to_500 n (by omega)]

/-- 500 至 2000 总吨段人身限额的精确一吨差分：恰增 1000。 -/
theorem personal_exact_increment_500_to_2000 (n : Nat) (h1 : 500 ≤ n) (h2 : n < 2000) :
    personalInjuryTonnageLimit (n + 1) = personalInjuryTonnageLimit n + 1000 := by
  rw [personal_limit_formula_500_to_2000 (n + 1) (by omega) (by omega),
    personal_limit_formula_500_to_2000 n h1 (by omega)]
  omega

/-- 2000 至 30000 总吨段人身限额的精确一吨差分：恰增 800。 -/
theorem personal_exact_increment_2000_to_30000 (n : Nat) (h1 : 2000 ≤ n) (h2 : n < 30000) :
    personalInjuryTonnageLimit (n + 1) = personalInjuryTonnageLimit n + 800 := by
  rw [personal_limit_formula_2000_to_30000 (n + 1) (by omega) (by omega),
    personal_limit_formula_2000_to_30000 n h1 (by omega)]
  omega

/-- 30000 至 70000 总吨段人身限额的精确一吨差分：恰增 600。 -/
theorem personal_exact_increment_30000_to_70000 (n : Nat) (h1 : 30000 ≤ n) (h2 : n < 70000) :
    personalInjuryTonnageLimit (n + 1) = personalInjuryTonnageLimit n + 600 := by
  rw [personal_limit_formula_30000_to_70000 (n + 1) (by omega) (by omega),
    personal_limit_formula_30000_to_70000 n h1 (by omega)]
  omega

/-- **各档闭式**：非人身伤亡限额逐段累加后的闭式表达。 -/
theorem non_personal_limit_formula_to_500 (n : Nat) (h : n ≤ 500) :
    nonPersonalInjuryTonnageLimit n = 250000 := by
  unfold nonPersonalInjuryTonnageLimit
  have h1 : n - 500 = 0 := Nat.sub_eq_zero_of_le h
  have h2 : n - 2000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h3 : n - 30000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h1, h2, h3, h4]
  simp

/-- 500 至 2000 总吨段非人身伤亡限额闭式：基数 250000，本档每吨 500。 -/
theorem non_personal_limit_formula_500_to_2000 (n : Nat) (h1 : 500 ≤ n) (h2 : n ≤ 2000) :
    nonPersonalInjuryTonnageLimit n = 250000 + 500 * (n - 500) := by
  unfold nonPersonalInjuryTonnageLimit
  rw [Nat.min_eq_left (by omega : n - 500 ≤ 1500)]
  have h3 : n - 2000 = 0 := Nat.sub_eq_zero_of_le h2
  have h4 : n - 30000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  have h5 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h3, h4, h5]
  simp

/-- 2000 至 30000 总吨段非人身伤亡限额闭式：第一档已累加为 1,000,000，本档每吨 400。 -/
theorem non_personal_limit_formula_2000_to_30000 (n : Nat) (h1 : 2000 ≤ n) (h2 : n ≤ 30000) :
    nonPersonalInjuryTonnageLimit n = 1000000 + 400 * (n - 2000) := by
  unfold nonPersonalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_left (by omega : n - 2000 ≤ 28000)]
  have h3 : n - 30000 = 0 := Nat.sub_eq_zero_of_le h2
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [h3, h4]
  omega

/-- 30000 至 70000 总吨段非人身伤亡限额闭式：前两档已累加为 12,200,000，本档每吨 300。 -/
theorem non_personal_limit_formula_30000_to_70000 (n : Nat) (h1 : 30000 ≤ n) (h2 : n ≤ 70000) :
    nonPersonalInjuryTonnageLimit n = 12200000 + 300 * (n - 30000) := by
  unfold nonPersonalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_right (by omega : 28000 ≤ n - 2000),
    Nat.min_eq_left (by omega : n - 30000 ≤ 40000)]
  have h4 : n - 70000 = 0 := Nat.sub_eq_zero_of_le h2
  rw [h4]
  omega

/-- 70000 总吨以上非人身伤亡限额闭式：前三档已累加为 24,200,000，本档每吨 200。 -/
theorem non_personal_limit_formula_above_70000 (n : Nat) (h : 70000 ≤ n) :
    nonPersonalInjuryTonnageLimit n = 24200000 + 200 * (n - 70000) := by
  unfold nonPersonalInjuryTonnageLimit
  rw [Nat.min_eq_right (by omega : 1500 ≤ n - 500),
    Nat.min_eq_right (by omega : 28000 ≤ n - 2000),
    Nat.min_eq_right (by omega : 40000 ≤ n - 30000)]

/-- **70000 总吨以上非人身限额的精确一吨差分（任意 n ≥ 70000）**：
    `n + 1` 相对 `n` 恰增 200，直接在实际函数上证明。 -/
theorem non_personal_exact_increment_above_70000 (n : Nat) (h : 70000 ≤ n) :
    nonPersonalInjuryTonnageLimit (n + 1) = nonPersonalInjuryTonnageLimit n + 200 := by
  rw [non_personal_limit_formula_above_70000 n h,
    non_personal_limit_formula_above_70000 (n + 1) (by omega)]
  omega

/-- 500 总吨以下（含 500）非人身限额为基数 250000，不随吨位增加。 -/
theorem non_personal_exact_increment_below_500 (n : Nat) (h : n < 500) :
    nonPersonalInjuryTonnageLimit (n + 1) = nonPersonalInjuryTonnageLimit n := by
  rw [non_personal_limit_formula_to_500 (n + 1) (by omega),
    non_personal_limit_formula_to_500 n (by omega)]

/-- 500 至 2000 总吨段非人身限额的精确一吨差分：恰增 500。 -/
theorem non_personal_exact_increment_500_to_2000 (n : Nat) (h1 : 500 ≤ n) (h2 : n < 2000) :
    nonPersonalInjuryTonnageLimit (n + 1) = nonPersonalInjuryTonnageLimit n + 500 := by
  rw [non_personal_limit_formula_500_to_2000 (n + 1) (by omega) (by omega),
    non_personal_limit_formula_500_to_2000 n h1 (by omega)]
  omega

/-- 2000 至 30000 总吨段非人身限额的精确一吨差分：恰增 400。 -/
theorem non_personal_exact_increment_2000_to_30000 (n : Nat) (h1 : 2000 ≤ n) (h2 : n < 30000) :
    nonPersonalInjuryTonnageLimit (n + 1) = nonPersonalInjuryTonnageLimit n + 400 := by
  rw [non_personal_limit_formula_2000_to_30000 (n + 1) (by omega) (by omega),
    non_personal_limit_formula_2000_to_30000 n h1 (by omega)]
  omega

/-- 30000 至 70000 总吨段非人身限额的精确一吨差分：恰增 300。 -/
theorem non_personal_exact_increment_30000_to_70000 (n : Nat) (h1 : 30000 ≤ n) (h2 : n < 70000) :
    nonPersonalInjuryTonnageLimit (n + 1) = nonPersonalInjuryTonnageLimit n + 300 := by
  rw [non_personal_limit_formula_30000_to_70000 (n + 1) (by omega) (by omega),
    non_personal_limit_formula_30000_to_70000 n h1 (by omega)]
  omega

/-- 70001 总吨处两套限额的数值回归：人身 48,400,400、非人身 24,200,200。 -/
theorem tonnage_limit_70001_exact :
    personalInjuryTonnageLimit 70001 = 48400400 ∧
      nonPersonalInjuryTonnageLimit 70001 = 24200200 := by
  decide

/-- 吨位越高限额越高：在 500、2000、30000、70000、80000 总吨各临界点严格递增。 -/
theorem tonnage_limit_rises_with_tonnage :
    personalInjuryTonnageLimit 500 < personalInjuryTonnageLimit 2000 ∧
      personalInjuryTonnageLimit 2000 < personalInjuryTonnageLimit 30000 ∧
      personalInjuryTonnageLimit 30000 < personalInjuryTonnageLimit 70000 ∧
      personalInjuryTonnageLimit 70000 < personalInjuryTonnageLimit 80000 := by
  decide

/-- 第二百一十九条第五项：不以船舶进行救助作业或者在被救船舶上进行救助作业的海难救助方，
    其赔偿责任限额按照 1500 总吨的船舶计算。 -/
@[legal_model]
def salvorDeemedTonnage : Nat := 1500

/-- 非船舶救助方的限额按 1500 总吨计算：人身 1,500,000、非人身 750,000 计算单位。 -/
theorem non_ship_salvor_uses_1500_ton_limit :
    salvorDeemedTonnage = 1500 ∧
      personalInjuryTonnageLimit salvorDeemedTonnage = 1500000 ∧
      nonPersonalInjuryTonnageLimit salvorDeemedTonnage = 750000 := by
  decide

/-- 第二百一十九条第四项：就港口工程、港池、航道和助航设施的损害提出的赔偿请求，
    在不影响第三项人身伤亡差额受偿的情况下，较第二项中的其他赔偿请求优先受偿。 -/
@[legal_model]
def portFacilityClaimPriority (isPortFacilityClaim : Bool) : Bool :=
  isPortFacilityClaim

/-- 港口、航道、助航设施损害请求处于优先受偿地位。 -/
theorem port_facility_claim_has_priority :
    portFacilityClaimPriority true = true ∧ portFacilityClaimPriority false = false := by
  decide

/-- 第二百一十九条第三项：第一项人身伤亡限额不足以支付全部人身伤亡请求的差额。 -/
@[legal_model]
def personalInjuryShortfall (limit claims : Nat) : Nat :=
  claims - limit

/-- 人身伤亡限额足以覆盖请求时，差额为零。 -/
theorem shortfall_zero_when_limit_covers (limit claims : Nat) (h : claims ≤ limit) :
    personalInjuryShortfall limit claims = 0 := by
  unfold personalInjuryShortfall
  omega

/-- 人身伤亡限额不足时差额为正，并与非人身伤亡请求并列从第二项数额中按比例受偿。 -/
theorem shortfall_joins_property_fund (limit claims : Nat) (h : limit < claims) :
    personalInjuryShortfall limit claims = claims - limit ∧
      0 < personalInjuryShortfall limit claims := by
  unfold personalInjuryShortfall
  omega

/-! ## 六、第二百二十条：旅客限额及其与第一百一十五条的关系 -/

/-- 第二百二十条：旅客人身伤亡每次事故限额的每名定额基准，175000 计算单位。 -/
@[legal_model]
def passengerLimitPerSeat : Nat := 175000

/-- 第二百二十条：海上旅客运输的旅客人身伤亡赔偿责任限制，按 175000 计算单位乘以
    船舶证书规定的载客定额计算。 -/
@[legal_model]
def passengerAccidentLimit (certifiedCapacity : Nat) : Nat :=
  passengerLimitPerSeat * certifiedCapacity

/-- 每名定额基准为 175000 计算单位。 -/
theorem passenger_limit_per_seat_is_175000 : passengerLimitPerSeat = 175000 := rfl

/-- 载客定额十人时，第二百二十条限额为 1,750,000 计算单位。 -/
theorem passenger_accident_limit_ten : passengerAccidentLimit 10 = 1750000 := by
  decide

/-- 第一百一十五条第一款第一项每名旅客 175000 计算单位的限额（原模块以 0.01 SDR 记录，
    此处换算回整数计算单位）。 -/
@[legal_model]
def art115PerPassengerLimitSdr : Nat :=
  MaritimePassengerCarriage.personalInjuryLimit / 100

/-- 换算后第一百一十五条每名旅客限额为 175000 计算单位。 -/
theorem art115_per_passenger_limit_is_175000 :
    art115PerPassengerLimitSdr = 175000 := by
  decide

/-- **两套旅客限额的关系**：第二百二十条的每次事故限额 = 第一百一十五条的每名旅客
    限额 × 船舶证书规定的载客定额。两者以同一 175000 计算单位为基准，满员请求时数值
    相等；区别在于前者是每年事故的总额限额，后者是每名旅客的单项限额。 -/
theorem passenger_limits_relation (capacity : Nat) :
    passengerAccidentLimit capacity = art115PerPassengerLimitSdr * capacity := by
  rw [art115_per_passenger_limit_is_175000]
  unfold passengerAccidentLimit
  rw [passenger_limit_per_seat_is_175000]

/-- 载客定额越高，第二百二十条的旅客每次事故限额越高。 -/
theorem passenger_limit_monotone {a b : Nat} (h : a ≤ b) :
    passengerAccidentLimit a ≤ passengerAccidentLimit b := by
  unfold passengerAccidentLimit
  exact Nat.mul_le_mul_left passengerLimitPerSeat h

/-! ## 七、第二百二十一条：同一事故请求总额与三读法（`interpretiveGap`） -/

/-- 第二百二十一条：请求总额的聚合——向船舶所有人、海难救助方本人和他们对其行为、
    过错负有责任的人员提出的请求合并计算。 -/
@[legal_model]
def sameAccidentAggregate (ownerClaims salvorClaims responsiblePersonClaims : Nat) : Nat :=
  ownerClaims + salvorClaims + responsiblePersonClaims

/-- 同一特定事故下，向所有人、救助方及负责人人员提出的请求合并为请求总额。 -/
theorem art221_binds_total_claims_against_all_responsible :
    sameAccidentAggregate 100000 200000 300000 = 600000 := by
  decide

/-- 第二百二十一条读法甲的限额合成：第 219 条人身伤亡限额与第 220 条旅客限额相加。 -/
@[legal_model]
def combinedLimitAdd (personalTonnageLimit passengerLimit : Nat) : Nat :=
  personalTonnageLimit + passengerLimit

/-- 第二百二十一条读法乙的限额合成：第 219 条人身伤亡限额与第 220 条旅客限额取较高者。 -/
@[legal_model]
def combinedLimitMax (personalTonnageLimit passengerLimit : Nat) : Nat :=
  max personalTonnageLimit passengerLimit

/-- 读法甲（相加）：两笔限额相加后对全部请求总额封顶。 -/
@[legal_model]
def payableUnderAdd (personalTonnageLimit passengerLimit passengerClaims otherPersonalClaims : Nat) : Nat :=
  min (combinedLimitAdd personalTonnageLimit passengerLimit)
    (passengerClaims + otherPersonalClaims)

/-- 读法乙（取高）：仅以两笔限额中较高者对全部请求总额封顶。 -/
@[legal_model]
def payableUnderMax (personalTonnageLimit passengerLimit passengerClaims otherPersonalClaims : Nat) : Nat :=
  min (combinedLimitMax personalTonnageLimit passengerLimit)
    (passengerClaims + otherPersonalClaims)

/-- 读法丙（分别适用）：旅客请求由第 220 条限额受偿，其他人员请求由第 219 条第一项
    人身伤亡吨位限额受偿。 -/
@[legal_model]
def payableUnderSeparate (personalTonnageLimit passengerLimit passengerClaims otherPersonalClaims : Nat) : Nat :=
  min passengerClaims passengerLimit + min otherPersonalClaims personalTonnageLimit

/-- **第二百二十一条的口径分歧（`interpretiveGap`）**：同一特定事故同时产生旅客人身
    伤亡与船员、第三人人身伤亡时，第 219 条第一项人身伤亡吨位限额与第 220 条旅客限额
    如何适用于「同一特定事故引起的……请求的总额」，条文未明示是相加、取高还是分别适用。
    取 1500 总吨船舶（人身伤亡吨位限额 1,500,000）、载客定额 10 人（旅客限额
    1,750,000），旅客请求 1,800,000、其他人员请求 1,450,000：相加读法受偿 3,250,000、
    取高读法受偿 1,750,000、分别适用读法受偿 3,200,000，三值两两不同。该口径分歧属
    解释空白，登记为 `interpretiveGap`，不作立法缺陷处理。 -/
theorem art221_three_readings_differ :
    payableUnderAdd (personalInjuryTonnageLimit 1500) (passengerAccidentLimit 10)
        1800000 1450000 = 3250000 ∧
      payableUnderMax (personalInjuryTonnageLimit 1500) (passengerAccidentLimit 10)
        1800000 1450000 = 1750000 ∧
      payableUnderSeparate (personalInjuryTonnageLimit 1500) (passengerAccidentLimit 10)
        1800000 1450000 = 3200000 ∧
      3250000 ≠ 1750000 ∧ 1750000 ≠ 3200000 ∧ 3250000 ≠ 3200000 := by
  decide

/-! ## 八、第二百二十二至二百二十四条：责任限制基金、保全解除与抵销 -/

/-- 第二百二十二条：责任限制基金数额为第 219 条或者第 220 条限额加上自事故发生之日起
    至基金设立之日止的相应利息。 -/
@[legal_model]
def fundAmount (liabilityLimit interest : Nat) : Nat :=
  liabilityLimit + interest

/-- 利息为正时，基金数额高于责任限额本身。 -/
theorem fund_exceeds_limit_with_interest {limit interest : Nat} (h : 0 < interest) :
    limit < fundAmount limit interest := by
  unfold fundAmount
  omega

/-- 第二百二十二条第二款：本章规定的任一责任人设立的基金，认定为由所有责任人设立。 -/
@[legal_model]
def fundDeemedByAllResponsible (anyResponsiblePersonFund : Bool) : Bool :=
  anyResponsiblePersonFund

/-- 一名责任人设立基金即拟制为全体责任人设立。 -/
theorem fund_established_by_one_deemed_by_all :
    fundDeemedByAllResponsible true = true ∧ fundDeemedByAllResponsible false = false := by
  decide

/-- 第二百二十三条前段：基金设立后，有权依第 216 条提出请求的任何人不得对责任人的
    任何财产行使任何权利。 -/
@[legal_model]
def propertyRightsBarred (fundEstablished : Bool) : Bool :=
  fundEstablished

/-- 第二百二十三条后段：已采取保全措施或者已提交担保的，法院应当及时解除保全措施
    或者退还担保。 -/
@[legal_model]
def securityReleased (fundEstablished : Bool) : Bool :=
  fundEstablished

/-- 基金设立后，对责任人的财产不得行使权利。 -/
theorem fund_bars_rights_against_property : propertyRightsBarred true = true := by
  decide

/-- 基金设立后，已采取的保全措施解除、已提交的担保退还。 -/
theorem fund_releases_security : securityReleased true = true := by
  decide

/-- 第二百二十四条：双方请求的相互抵销余额（绝对差额）。 -/
@[legal_model]
def setOffBalance (claim counterClaim : Nat) : Nat :=
  if counterClaim ≤ claim then claim - counterClaim else counterClaim - claim

/-- 未抵销时对请求金额直接适用限额的对照函数。 -/
@[legal_model]
def limitOnGrossClaim (liabilityLimit claim : Nat) : Nat :=
  min liabilityLimit claim

/-- 第二百二十四条：限额仅适用于抵销后的差额。 -/
@[legal_model]
def limitAfterSetOff (liabilityLimit claim counterClaim : Nat) : Nat :=
  min liabilityLimit (setOffBalance claim counterClaim)

/-- 相等金额的双方请求抵销后余额为零。 -/
theorem setoff_equal_claims_zero (a : Nat) : setOffBalance a a = 0 := by
  unfold setOffBalance
  simp

/-- 限额只适用于抵销后的差额，而不是请求总额。 -/
theorem setoff_limit_applies_to_net_difference (limit claim counterClaim : Nat) :
    limitAfterSetOff limit claim counterClaim =
      min limit (setOffBalance claim counterClaim) := rfl

/-- 抵销改变受偿数额：限额 750,000、请求 900,000、反请求 300,000 时，对总额封顶为
    750,000，对差额则仅 600,000。 -/
theorem setoff_changes_amount_under_limit :
    limitOnGrossClaim 750000 900000 = 750000 ∧
      limitAfterSetOff 750000 900000 300000 = 600000 := by
  decide

/-- 基金分配沿用内核比例分配分子的守恒：各请求分子之和等于基金 × 权重和。 -/
theorem fund_distribution_numerators_conserve (fund : Nat) (claims : List Weighted) :
    ((proRataNumerator fund claims).map Prod.snd).sum = fund * totalWeight claims :=
  numerator_conserve fund claims

/-! ## 九、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百一十九条原文与版本定位（主法源：吨位分段限额）。引文逐字取自
    `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 219, "0"⟩
  quotation := "除本法第二百二十条另有规定外，海事赔偿责任限制，依照下列规定计算赔偿责任限额：\n（一）关于人身伤亡的赔偿请求\n1.300总吨至500总吨的船舶，赔偿责任限额为500000计算单位；\n2.超过500总吨的船舶，500总吨以下部分适用本项第1目的规定，500总吨以上的部分，应当增加下列数额：\n501总吨至2000总吨的部分，每总吨增加1000计算单位；\n2001总吨至30000总吨的部分，每总吨增加800计算单位；\n30001总吨至70000总吨的部分，每总吨增加600计算单位；\n超过70000总吨的部分，每总吨增加400计算单位。\n（二）关于非人身伤亡的赔偿请求\n1.300总吨至500总吨的船舶，赔偿责任限额为250000计算单位；\n2.超过500总吨的船舶，500总吨以下部分适用本项第1目的规定，500总吨以上的部分，应当增加下列数额：\n501总吨至2000总吨的部分，每总吨增加500计算单位；\n2001总吨至30000总吨的部分，每总吨增加400计算单位；\n30001总吨至70000总吨的部分，每总吨增加300计算单位；\n超过70000总吨的部分，每总吨增加200计算单位。\n（三）依照第一项规定的限额，不足以支付全部人身伤亡的赔偿请求的，其差额应当与非人身伤亡的赔偿请求并列，从第二项数额中按照比例受偿。\n（四）在不影响第三项关于人身伤亡赔偿请求的情况下，就港口工程、港池、航道和助航设施的损害提出的赔偿请求，应当较第二项中的其他赔偿请求优先受偿。\n（五）不以船舶进行救助作业或者在被救船舶上进行救助作业的海难救助方，其赔偿责任限额按照1500总吨的船舶计算。\n不满300总吨的船舶，以及从事沿海作业的船舶，其赔偿责任限额由国务院交通运输主管部门制定，报国务院批准后施行。\n与船舶发生碰撞的非用于军事的或者政府公务的其他船艇，适用同一赔偿责任限额。"

/-- 第二百一十三条原文：适格主体与承租人、经营人、管理人的适用。 -/
@[legal_source] def statuteText213 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 213, "0"⟩
  quotation := "船舶所有人、海难救助方，对本法第二百一十六条规定的海事赔偿请求，可以依照本章规定限制赔偿责任。\n船舶承租人、船舶经营人和船舶管理人适用本章有关船舶所有人的规定。"

/-- 第二百一十四条原文：对所有人、救助方外人员提出请求时的限制。 -/
@[legal_source] def statuteText214 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 214, "0"⟩
  quotation := "本法第二百一十六条规定的海事赔偿请求向船舶所有人、海难救助方之外的人员提出，船舶所有人、海难救助方对该人员的行为、过错负有责任的，该人员可以依照本章规定限制赔偿责任。"

/-- 第二百一十五条原文：保险人享受相同责任限制。 -/
@[legal_source] def statuteText215 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 215, "0"⟩
  quotation := "被保险人依照本章规定可以限制赔偿责任的，对该海事赔偿请求承担责任的保险人，有权依照本章规定享受相同的赔偿责任限制。"

/-- 第二百一十六条原文：可限制责任的海事赔偿请求清单与方式、合同报酬例外。 -/
@[legal_source] def statuteText216 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 216, "0"⟩
  quotation := "下列海事赔偿请求，除本法第二百一十七条和第二百一十八条另有规定外，无论赔偿责任的基础有何不同，责任人均可以依照本章规定限制赔偿责任：\n（一）在船上发生的或者与船舶营运、救助作业直接相关的人身伤亡或者财产的灭失、损坏，包括对港口工程、港池、航道和助航设施造成的损坏，以及由此引起的相应损失的赔偿请求；\n（二）海上货物运输因迟延交付或者旅客及其行李运输因迟延到达造成损失的赔偿请求；\n（三）与船舶营运或者救助作业直接相关的，侵犯非合同权利的行为造成其他损失的赔偿请求；\n（四）责任人以外的其他人，为避免或者减少责任人依照本章规定可以限制赔偿责任的损失而采取措施的赔偿请求，以及因此项措施造成进一步损失的赔偿请求。\n前款所列赔偿请求，无论提出的方式有何不同，均可以限制赔偿责任。但是，第四项涉及责任人以合同约定支付报酬的，不得援用本条赔偿责任限制的规定。"

/-- 第二百一十七条原文：本章不适用的六项情形。 -/
@[legal_source] def statuteText217 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 217, "0"⟩
  quotation := "本章规定不适用于下列各项：\n（一）对救助款项或者共同海损分摊的请求；\n（二）本法第十二章第二节规定的船舶油类污染损害责任的赔偿请求；\n（三）有关沉没、遇难、搁浅或者被弃船舶及船上物件、货物的打捞、清除、拆毁或者无害化费用的请求；\n（四）中华人民共和国缔结或者参加的国际核能损害责任限制公约规定的核能损害的赔偿请求；\n（五）核动力船舶造成的核能损害的赔偿请求；\n（六）船舶所有人或者海难救助方的受雇人提出的赔偿请求，依照相关法律船舶所有人或者海难救助方对该类赔偿请求无权限制赔偿责任，或者该项法律作了高于本章规定的赔偿责任限额的规定。"

/-- 第二百一十八条原文：故意或者轻率行为导致的失权。 -/
@[legal_source] def statuteText218 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 218, "0"⟩
  quotation := "经证明，引起赔偿请求的损失是因责任人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，该责任人无权依照本章规定限制赔偿责任。"

/-- 第二百二十条原文：旅客每次事故人身伤亡限额。 -/
@[legal_source] def statuteText220 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 220, "0"⟩
  quotation := "海上旅客运输的旅客人身伤亡赔偿责任限制，按照175000计算单位乘以船舶证书规定的载客定额计算赔偿责任限额。"

/-- 第二百二十一条原文：限额适用于同一特定事故的请求总额。 -/
@[legal_source] def statuteText221 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 221, "0"⟩
  quotation := "本法第二百一十九条和第二百二十条规定的赔偿责任限额，适用于同一特定事故引起的，向船舶所有人、海难救助方本人和他们对其行为、过错负有责任的人员提出的请求的总额。"

/-- 第二百二十二条原文：责任限制基金的设立与拟制。 -/
@[legal_source] def statuteText222 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 222, "0"⟩
  quotation := "责任人要求依照本法规定限制赔偿责任的，可以在有管辖权的法院设立责任限制基金。基金数额分别为本法第二百一十九条、第二百二十条规定的限额，加上自事故发生之日起至基金设立之日止的相应利息。\n本章规定的任一责任人设立的基金应当认定为由所有责任人设立。"

/-- 第二百二十三条原文：基金设立后禁止对财产行使权利与解除保全。 -/
@[legal_source] def statuteText223 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 223, "0"⟩
  quotation := "责任人设立责任限制基金后，有权依据本法第二百一十六条规定提出请求的任何人，不得对责任人的任何财产行使任何权利；已设立责任限制基金的责任人的船舶或者其他财产已经被采取保全措施，或者基金设立人已经提交担保的，法院应当及时解除保全措施或者退还担保。"

/-- 第二百二十四条原文：反请求抵销与差额限额。 -/
@[legal_source] def statuteText224 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 224, "0"⟩
  quotation := "享受本章规定的责任限制的人，就同一事故向请求人提出反请求的，双方的请求金额应当相互抵销，本章规定的赔偿责任限额仅适用于两个请求金额之间的差额。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, eligibleSubject, chartererOperatorManagerAsOwner,
   thirdPartyMayLimit, insurerSharesLimit, conductBarsLimitation, limitableClaimList,
   claimKindListed, contractRewardExcluded, excludedClaimList, limitationApplies,
   basePersonalInjuryLimit, baseNonPersonalInjuryLimit, personalInjuryTonnageLimit,
   nonPersonalInjuryTonnageLimit, salvorDeemedTonnage, portFacilityClaimPriority,
   personalInjuryShortfall, passengerLimitPerSeat, passengerAccidentLimit,
   art115PerPassengerLimitSdr, sameAccidentAggregate, combinedLimitAdd, combinedLimitMax,
   payableUnderAdd, payableUnderMax, payableUnderSeparate, fundAmount,
   fundDeemedByAllResponsible, propertyRightsBarred, securityReleased, setOffBalance,
   limitOnGrossClaim, limitAfterSetOff)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十一章海事赔偿责任限制（第二百一十三至二百二十四条）：适格主体为船舶所有人、海难救助方，承租人、经营人和管理人适用所有人规定；对所有人行为、过错负责的第三人可限制责任，保险人享受相同限额，故意或者明知可能造成损失而轻率的作为、不作为导致失权；第二百一十六条四项请求为封闭列举，第四项合同约定报酬除外，第二百一十七条六项排除优先于列举，第二百一十八条失权优先于列举；第二百一十九条人身伤亡与非人身伤亡两套分段吨位限额按总吨位累加，人身限额恒为非人身限额的 2 倍，限额随吨位单调不减，段内线性递增，1500 总吨时人身 1,500,000、非人身 750,000 计算单位；第二百二十条旅客每次事故限额 175000 × 载客定额，与第一百一十五条每名旅客 175000 计算单位限额在满员时数值相等但适用结构不同；第二百二十一条同一事故请求总额的三种读法产生不同结果，登记为 interpretiveGap；第二百二十二至二百二十四条基金为限额加利息，任一责任人设立视为全体设立，基金设立后不得对财产行使权利并解除保全、退还担保，反请求抵销后限额只适用于差额，基金分配复用比例分配分子守恒"
      scopeNote := "覆盖第二百一十三至二百二十四条共 12 条。第二百一十九条两套分段限额按计算单位整数记录，300 总吨以下与沿海作业船舶限额属国务院交通运输主管部门的授权立法，不在模块中赋值；第二百二十一条三读法并列呈现，登记为解释空白；第二百一十五条、第二百二十二至二百二十四条仅建模限额资格、基金拟制、保全解除与抵销结构，具体诉讼程序与利息计算不展开"
      supporting :=
        [⟨statuteText213, .relatedProvision, "第二百一十三条提供适格主体与承租人、经营人、管理人适用所有人规定"⟩,
         ⟨statuteText214, .relatedProvision, "第二百一十四条提供对所有人、救助方外人员提出请求时的限制"⟩,
         ⟨statuteText215, .relatedProvision, "第二百一十五条提供保险人享受相同责任限制"⟩,
         ⟨statuteText216, .relatedProvision, "第二百一十六条提供四项可限制请求清单与合同报酬例外"⟩,
         ⟨statuteText217, .relatedProvision, "第二百一十七条提供六项排除情形"⟩,
         ⟨statuteText218, .relatedProvision, "第二百一十八条提供故意或者轻率行为的失权"⟩,
         ⟨statuteText220, .relatedProvision, "第二百二十条提供旅客每次事故限额 175000 × 载客定额"⟩,
         ⟨statuteText221, .relatedProvision, "第二百二十一条提供限额适用于同一事故请求总额的合并口径"⟩,
         ⟨statuteText222, .relatedProvision, "第二百二十二条提供责任限制基金数额与任一责任人设立的拟定"⟩,
         ⟨statuteText223, .relatedProvision, "第二百二十三条提供基金设立后禁止对财产行使权利与解除保全"⟩,
         ⟨statuteText224, .relatedProvision, "第二百二十四条提供反请求抵销与差额限额"⟩]
      assumptions := ["金额以计算单位（SDR）的整数记录；与 MaritimePassengerCarriage 的 0.01 SDR 口径通过除以 100 换算", "第二百一十九条吨位限额以超额吨位取 min 截段的累加式定义，对任意自然数总吨给出数值；300 总吨以下沿用基数仅作函数完备化，沿海作业船舶与不满 300 总吨船舶的限额由国务院交通运输主管部门制定", "第二百一十九条人身伤亡差额以 Nat 截断减法计算，仅在请求超过限额时为正", "第二百二十条的载客定额是船舶证书规定的事实输入", "第二百二十一条的相加、取高、分别适用三种读法并列建模，不选取唯一解释", "第二百二十二条基金利息只以正数存在性证明基金高于限额，不建利率与计息期间公式"]
      externalFacts := ["船舶所有人、海难救助方身份、船舶承租人、船舶经营人和船舶管理人身份", "提出请求的人员是否为所有人、救助方之外的人员，所有人、救助方是否对其行为、过错负有责任", "被保险人是否可以限制赔偿责任、保险人是否对该海事赔偿请求承担责任", "损失是否因责任人故意或者明知可能造成损失而轻率地作为或者不作为造成", "请求是否属于第二百一十六条四项清单之一、是否涉及以合同约定支付报酬", "请求是否属于第二百一十七条六项排除情形之一，受雇人请求所依据的相关法律是否禁止限制或者规定了更高限额", "船舶总吨位是否在 300 至 500、500 至 2000、2000 至 30000、30000 至 70000 或者 70000 以上，海难救助方是否属于不以船舶进行救助作业或者在被救船舶上进行救助作业的一方", "是否属于港口工程、港池、航道和助航设施的损害请求", "船舶证书规定的载客定额", "同一特定事故中旅客请求与其他人员请求的金额、向所有人、救助方及负责人人员提出的请求金额", "基金设立事实、自事故发生之日起至基金设立之日止的利息数额、是否已采取保全措施或者已提交担保", "反请求是否针对同一事故提出及其金额"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation
