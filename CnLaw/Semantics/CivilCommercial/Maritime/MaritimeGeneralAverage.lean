import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage — 共同海损

来源：`corpus/maritime_law.md` 第十章「共同海损」（第二百零二条至第二百一十二条，共 11 条），
2025-10-28 修订本，2026-05-01 施行。本模块覆盖第十章全部 11 条。

## 一、共同海损的构成与排除（第二百零二条）

1. **构成要件**：同一海上航程中、船舶、货物和其他财产遭遇共同危险、为了共同安全、
   有意地、合理地采取措施、所直接造成的特殊牺牲、支付的特殊费用。
   `GeneralAverageAct` 以六个布尔要件承载，`qualifiesAsGeneralAverage` 取合取。
2. **不得列入**：因迟延造成的损失（船期损失、行市损失以及其他间接损失）与
   船舶、货物或者其他财产泄漏污染物造成的损失或者费用。
   `excludedFromGeneralAverage` 取三项排除的析取，
   `allowable` 把「构成要件齐备且不落入排除」合取为可否列入的判据。

## 二、避难港费用与代替费用（第二百零三条、第二百零四条）

1. **避难港费用（第二百零三条）**：船舶因意外、牺牲或者其他特殊情况损坏，为安全完成
   本航程驶入避难港、避难地点或者驶回装货港、装货地点进行必要修理，额外停留期间的
   港口费、船员工资给养、燃料物料及卸载储存重装搬移的损失费用，应当列入共同海损。
   `portOfRefugeExpensesAllowable` 把「损坏 + 为安全完成本航程 + 必要修理」三要件合取；
   `portOfRefugeItems` 枚举四项费用。
2. **代替费用上限（第二百零四条）**：`substitutedExpense additional original =
   min additional original`，即列入共同海损的代替费用不得超过被代替的共同海损特殊费用。
   `substituted_expense_le_original` 证成上限；被代替费用为零时上限为零。

## 三、举证责任与过失（第二百零五条、第二百零六条）

1. **举证责任（第二百零五条）**：`burdenOfProofOnClaimant` 把「提出分摊请求的一方承担
   证明其损失应当列入共同海损的举证责任」记录为请求方举证；`allowableOnlyIfProven`
   说明未经证明的损失不得列入。
2. **过失不影响分摊请求权（第二百零六条）**：事故可能由一方过错造成，不影响该方要求
   分摊共同海损的权利；但非过错方或者过错方可以就此项过错提出赔偿请求或者进行抗辩。
   `gaContributionRightPreserved` 记录分摊请求权不因可能存在的过失而消灭；
   `faultDefencesAvailable` 记录就此项过错的赔偿请求或者抗辩。

## 四、三套共同海损牺牲金额（第二百零七条）

1. **船舶**：`shipSacrificeByRepair`（实际支付的合理修理费 − 合理以新换旧的扣减额）；
   `shipSacrificeUnrepaired`（牺牲造成的合理贬值，但不得超过估计的修理费，即
   `min 合理贬值 估计修理费`）；`shipSacrificeTotalLoss`（完好状态估计价值 − 不属于
   共同海损损坏的估计修理费 − 受损后的价值）。
2. **货物**：`cargoSacrificeLost`（装船时价值 + 保险费 + 总运费 − 由于牺牲无需支付的运费）。
   总运费与因牺牲免付的运费分开输入：已预付且不可退的运费不因牺牲免付，不得与总运费相减抵销。
   仅当免付运费不超过总运费时返回 `some` 金额；免付运费超过总运费属越界输入，返回 `none` 拒绝，
   不以自然数截断掩盖。
   `cargoSacrificeDamagedSold`（装船时价值 + 保险费 + 运费 − 出售净得）。
3. **运费**：`freightSacrifice`（运费损失金额 − 为取得该项运费本应支付但因牺牲无需支付的
   营运费用）。

## 五、三套共同海损分摊价值与分摊守恒（第二百零八条）

1. **船舶分摊价值**：`shipContributoryBySound`（航程终止时完好价值 − 不属于共同海损的
   损失金额），或者 `shipContributoryByActual`（航程终止时实际价值 + 共同海损牺牲金额）。
2. **货物分摊价值**：`cargoContributoryByShipped`（装船时价值 + 保险费 + 运费 − 不属于
   共同海损的损失金额 − 承运人承担风险的运费）；`cargoContributoryBySale`（抵达目的港前
   售出的：出售净得金额 + 共同海损牺牲金额）。旅客的行李和私人物品不分摊共同海损
   （`passengerLuggageContributory = false`）。
3. **运费分摊价值**：`freightContributory`（承运人承担风险并于航程终止时有权收取的运费
   − 共同海损事故发生后为完成本航程所支付的营运费用 + 共同海损牺牲金额）。
4. **分摊比例** = 该方分摊价值 ÷ 分摊价值总额（分母 `totalContributoryValue`，即
   `totalWeight` 的别名）；`contributionNumerators` 直接复用 `proRataNumerator`。
   `contribution_numerators_sum` 证明各分摊方的分子之和 =
   牺牲总额 × 分摊价值总额；`contribution_sum_eq_sacrifice_of_divides` 证明在
   分摊价值总额整除牺牲总额的情形下，按 `contributionAmount` 换算的各分摊额之和
   恰等于共同海损牺牲总额。

## 六、未申报、谎报与低报（第二百零九条）

未申报或者谎报的货物应当参加分摊，其遭受的特殊牺牲不得列入共同海损；不正当低报的，
按实际价值分摊，发生牺牲时按申报价值计算牺牲金额（`undeclaredCargoParticipates`、
`undeclaredCargoSacrificeAllowable`、`underdeclaredContributoryValue`、
`underdeclaredSacrificeBasis`）。

## 七、利息、担保与理算规则的适用（第二百一十至二百一十二条）

1. **利息（第二百一十条）**：对共同海损特殊牺牲和垫付的共同海损特殊费用应当计算利息
   （`interestBearing`）；利率、期间与起算点条文未定，属解释空白。
2. **担保（第二百一十一条）**：经利害关系人要求各分摊方应当提供共同海损担保；以保证金
   方式提供的，交由海损理算机构以保管人名义存入银行；保证金的提供、使用或者退还，
   不影响各方最终的分摊责任（`securityRequired`、`depositCustodianIsAdjuster`、
   `finalLiabilityAfterSecurity`）。
3. **理算规则（第二百一十二条）**：适用合同约定的理算规则；合同未约定的，适用本章规定
   （`adjustmentRuleEffective`、`chapterRuleApplies`）。

## 八、发现的解释空白（登记为 `interpretiveGap`，不作立法缺陷）

1. **第二百零八条「受益方」与未获救货物的分摊**：条文以「受益方」限定分摊主体，但
   分摊价值公式未明文扣除已灭失而未获救的货物。一种读法是只有获救财产的受益方分摊；
   另一种读法是凡有分摊价值的货物均参加。`nonSalvedCargoContributes` 记录两种读法，
   `non_salved_cargo_readings_differ` 证明二者对同一未获救货物给出相反结论。
2. **第二百零七条「合理的以新换旧的扣减额」**：条文只要求「合理」，未给计算公式，
   属外部裁量。
3. **第二百一十条利息的利率、起算与截止**：条文只说「应当计算利息」，未定利率、
   计息期间与起算点。
4. **第二百零九条「未申报」「谎报」「不正当低报」的认定与举证**：条文未规定认定标准
   与举证责任分配，与第二百零五条的一般举证责任如何衔接存在解释空间。
5. **第二百零三条「其他特殊情况」的外延**：与「意外、牺牲」并列的兜底情形边界未明。

## 九、建模口径

1. 金额以自然数记录，不指定单位；比例为整数百分比之外的除法为 `Nat` 整除；
   分摊守恒另给分子层面的精确等式与整除情形下的分摊额守恒式。
   第二百零七条货物灭失的牺牲金额以 `Option Nat` 承载：合法输入返回 `some`，越界输入返回 `none`。
2. 「共同危险」「合理」「有意」「直接造成」「受益」等事实与价值判断属外部事实，
   以布尔项或者外部输入记录。
3. 共同海损的构成以第二百零二条六要件合取，排除以三项析取，二者与 `allowable`
   闭合；第二百零四条上限只约束「列入共同海损的代替费用」，不改变被代替费用本身。
4. 第二百一十一条的保证金只是担保方式，其提供、使用或者退还均不改变最终分摊责任；
   保证金的具体会计处理不在本模块展开。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、条文覆盖与章数核算 -/

/-- 第十章的条文数：十一条（第二百零二至二百一十二条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 11

/-- 第十章共十一条。 -/
theorem chapter_article_count : chapterArticleCount = 11 := rfl

/-- 条号是否落在本模块覆盖的第二百零二至二百一十二条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (202 ≤ n ∧ n ≤ 212)

/-- 边界：第二百零二条在覆盖内。 -/
theorem article_202_covered : coveredArticle 202 = true := by decide

/-- 边界：第二百一十二条在覆盖内。 -/
theorem article_212_covered : coveredArticle 212 = true := by decide

/-- 边界：第二百零一条不在覆盖内。 -/
theorem article_201_excluded : coveredArticle 201 = false := by decide

/-! ## 二、第二百零二条：共同海损的构成与排除 -/

/-- 共同海损行为的六项构成要件的承载结构：同一海上航程、共同危险、为了共同安全、
    有意、合理、直接造成特殊牺牲或者特殊费用。 -/
@[legal_auxiliary "共同海损构成要件的承载结构，本身不作出法律判断"]
structure GeneralAverageAct where
  /-- 同一海上航程中。 -/
  sameVoyage : Bool
  /-- 船舶、货物和其他财产遭遇共同危险。 -/
  commonDanger : Bool
  /-- 为了共同安全。 -/
  commonSafetyPurpose : Bool
  /-- 有意地采取措施。 -/
  intentional : Bool
  /-- 合理地采取措施。 -/
  reasonable : Bool
  /-- 直接造成特殊牺牲、支付特殊费用。 -/
  directLoss : Bool
  deriving DecidableEq, Repr

/-- 第二百零二条第一款的构成要件：六项要件全部具备才构成共同海损。 -/
@[legal_model]
def qualifiesAsGeneralAverage (act : GeneralAverageAct) : Bool :=
  act.sameVoyage && act.commonDanger && act.commonSafetyPurpose &&
    act.intentional && act.reasonable && act.directLoss

/-- 六项构成要件全部具备时，构成共同海损。 -/
theorem general_average_requires_all_elements :
    qualifiesAsGeneralAverage
      { sameVoyage := true, commonDanger := true, commonSafetyPurpose := true,
        intentional := true, reasonable := true, directLoss := true } = true := rfl

/-- 缺少「遭遇共同危险」要件的，不构成共同海损。 -/
theorem general_average_without_common_danger :
    qualifiesAsGeneralAverage
      { sameVoyage := true, commonDanger := false, commonSafetyPurpose := true,
        intentional := true, reasonable := true, directLoss := true } = false := rfl

/-- 不是直接造成的损失的，不构成共同海损。 -/
theorem general_average_without_direct_loss :
    qualifiesAsGeneralAverage
      { sameVoyage := true, commonDanger := true, commonSafetyPurpose := true,
        intentional := true, reasonable := true, directLoss := false } = false := rfl

/-- 第二百零二条第二款、第三款：迟延损失（含间接损失）与污染物损失、费用的排除。 -/
@[legal_model]
def excludedFromGeneralAverage (isDelayLoss isIndirectLoss isPollutionLoss : Bool) : Bool :=
  isDelayLoss || isIndirectLoss || isPollutionLoss

/-- 迟延造成的损失（船期损失、行市损失以及其他间接损失）不得列入共同海损。 -/
theorem delay_loss_excluded :
    excludedFromGeneralAverage true false false = true := rfl

/-- 其他间接损失不得列入共同海损。 -/
theorem indirect_loss_excluded :
    excludedFromGeneralAverage false true false = true := rfl

/-- 泄漏污染物造成的损失或者支付的费用不得列入共同海损。 -/
theorem pollution_loss_excluded :
    excludedFromGeneralAverage false false true = true := rfl

/-- `allowable` 把构成要件与排除事由合取为「可否列入共同海损」的判据。 -/
@[legal_model]
def allowable (act : GeneralAverageAct) (isDelayLoss isIndirectLoss isPollutionLoss : Bool) : Bool :=
  qualifiesAsGeneralAverage act &&
    !excludedFromGeneralAverage isDelayLoss isIndirectLoss isPollutionLoss

/-- 构成要件齐备且不落入排除的，可以列入共同海损。 -/
theorem allowable_all_elements :
    allowable
      { sameVoyage := true, commonDanger := true, commonSafetyPurpose := true,
        intentional := true, reasonable := true, directLoss := true }
      false false false = true := rfl

/-- 迟延损失即使其他要件齐备，也不得列入共同海损。 -/
theorem excluded_loss_not_allowable (act : GeneralAverageAct) :
    allowable act true false false = false := by
  simp [allowable, excludedFromGeneralAverage]

/-! ## 三、第二百零三条：避难港费用 -/

/-- 第二百零三条：船舶损坏、为安全完成本航程、进行必要修理三要件齐备时，
    额外停留期间的港口费、船员工资给养、燃料物料以及卸载储存重装搬移的损失费用列入共同海损。 -/
@[legal_model]
def portOfRefugeExpensesAllowable (vesselDamaged forSafeCompletion repairsNecessary : Bool) : Bool :=
  vesselDamaged && forSafeCompletion && repairsNecessary

/-- 三要件齐备的避难港额外费用可以列入共同海损。 -/
theorem port_of_refuge_expenses_allowable :
    portOfRefugeExpensesAllowable true true true = true := rfl

/-- 不是为了安全完成本航程的，不列入共同海损。 -/
theorem port_of_refuge_requires_safe_completion :
    portOfRefugeExpensesAllowable true false true = false := rfl

/-- 不是进行必要修理的，不列入共同海损。 -/
theorem port_of_refuge_requires_repair :
    portOfRefugeExpensesAllowable true true false = false := rfl

/-- 第二百零三条列举的四项避难港额外费用项目。 -/
@[legal_model]
def portOfRefugeItems : List String :=
  [ "港口费",
    "船员工资、给养",
    "船舶所消耗的燃料、物料",
    "为修理而卸载、储存、重装或者搬移船上货物、燃料、物料以及其他财产所造成的损失、支付的费用" ]

/-- 第二百零三条列举的避难港额外费用共四项。 -/
theorem port_of_refuge_items_count : portOfRefugeItems.length = 4 := rfl

/-! ## 四、第二百零四条：代替费用上限 -/

/-- 第二百零四条：列入共同海损的代替费用不得超过被代替的共同海损特殊费用。 -/
@[legal_model]
def substitutedExpense (additional original : Nat) : Nat :=
  min additional original

/-- 列入共同海损的代替费用恒不超过被代替的共同海损特殊费用。 -/
theorem substituted_expense_le_original (additional original : Nat) :
    substitutedExpense additional original ≤ original :=
  Nat.min_le_right _ _

/-- 代替费用也不超过实际支付的额外费用。 -/
theorem substituted_expense_le_additional (additional original : Nat) :
    substitutedExpense additional original ≤ additional :=
  Nat.min_le_left _ _

/-- 额外费用不超过被代替费用时，按实际额外费用列入。 -/
theorem substituted_expense_within_original_keeps_additional (additional original : Nat)
    (h : additional ≤ original) :
    substitutedExpense additional original = additional :=
  Nat.min_eq_left h

/-- 额外费用超过被代替费用时，以被代替费用为上限列入。 -/
theorem substituted_expense_exceeds_original_capped (additional original : Nat)
    (h : original ≤ additional) :
    substitutedExpense additional original = original :=
  Nat.min_eq_right h

/-- 可以列入共同海损的代替费用，须以「被代替费用可以列为共同海损 + 支付额外费用」为前提。 -/
@[legal_model]
def substitutionAllowed (originalExpenseAllowable additionalExpense : Bool) : Bool :=
  originalExpenseAllowable && additionalExpense

/-- 被代替费用本身不能列为共同海损的，不得作为代替费用列入。 -/
theorem substitution_requires_allowable_original :
    substitutionAllowed false true = false := rfl

/-! ## 五、第二百零五条：举证责任 -/

/-- 第二百零五条：提出共同海损分摊请求的一方承担举证责任。 -/
@[legal_model]
def burdenOfProofOnClaimant (claimantProves : Bool) : Bool :=
  claimantProves

/-- 未经证明的损失不得列入共同海损。 -/
@[legal_model]
def allowableOnlyIfProven (proven : Bool) : Bool :=
  proven

/-- 提出分摊请求的一方应当承担举证责任。 -/
theorem claimant_bears_burden : burdenOfProofOnClaimant true = true := rfl

/-- 未经证明的，不列入共同海损。 -/
theorem unproven_claim_not_allowable : allowableOnlyIfProven false = false := rfl

/-! ## 六、第二百零六条：过失与共同海损 -/

/-- 第二百零六条：事故可能由一方过错造成，不影响该方要求分摊共同海损的权利。 -/
@[legal_model]
def gaContributionRightPreserved (_faultPossible : Bool) : Bool :=
  true

/-- 可能存在的过错不消灭分摊请求权。 -/
theorem contribution_right_survives_fault :
    gaContributionRightPreserved true = true := rfl

/-- 非过错方或者过错方可以就此项过错提出赔偿请求或者进行抗辩。 -/
@[legal_model]
def faultDefencesAvailable (faultPossible : Bool) : Bool :=
  faultPossible

/-- 存在过错的，可以提出赔偿请求或者抗辩。 -/
theorem fault_defence_available : faultDefencesAvailable true = true := rfl

/-! ## 七、第二百零七条：三套共同海损牺牲金额公式 -/

/-- 船舶已修理：实际支付的合理修理费减合理以新换旧的扣减额。 -/
@[legal_model]
def shipSacrificeByRepair (repairCost newForOldDeduction : Nat) : Nat :=
  repairCost - newForOldDeduction

/-- 船舶尚未修理：牺牲造成的合理贬值，但不得超过估计的修理费。 -/
@[legal_model]
def shipSacrificeUnrepaired (reasonableDepreciation estimatedRepair : Nat) : Nat :=
  min reasonableDepreciation estimatedRepair

/-- 船舶实际全损或者修理费超过修复后价值：完好状态估计价值减不属于共同海损的
    估计修理费和受损后的价值。 -/
@[legal_model]
def shipSacrificeTotalLoss (soundValue nonGARepair damagedValue : Nat) : Nat :=
  soundValue - nonGARepair - damagedValue

/-- 第二百零七条第（二）项：货物灭失，共同海损牺牲金额为装船时价值加保险费加运费，
    减除由于牺牲无需支付的运费。`totalFreight` 是货物项下应付的总运费，`savedFreight` 是
    因牺牲无需支付、依法应予减除的运费；二者分开输入，不相互抵销。已预付且不可退的运费
    属于总运费，因牺牲并未免付（`savedFreight` 不含该部分），故仍计入牺牲金额。
    仅在有效域 `savedFreight ≤ totalFreight` 返回 `some` 金额；`savedFreight > totalFreight`
    属非法输入（免付运费超过总运费），返回 `none` 拒绝，不以自然数截断为下限。 -/
@[legal_model]
def cargoSacrificeLost (shippedValue insurance totalFreight savedFreight : Nat) : Option Nat :=
  if savedFreight ≤ totalFreight then
    some (shippedValue + insurance + (totalFreight - savedFreight))
  else
    none

/-- 货物损坏并在就损坏程度达成协议前售出：装船时价值加保险费加运费与出售净得的差额。 -/
@[legal_model]
def cargoSacrificeDamagedSold (shippedValue insurance freight netProceeds : Nat) : Nat :=
  shippedValue + insurance + freight - netProceeds

/-- 运费共同海损牺牲：运费损失金额减为取得该项运费本应支付但因牺牲无需支付的营运费用。 -/
@[legal_model]
def freightSacrifice (freightLost operatingExpensesSaved : Nat) : Nat :=
  freightLost - operatingExpensesSaved

/-- 船舶已修理的牺牲金额不超过实际支付的修理费。 -/
theorem ship_sacrifice_repair_le_cost (repairCost newForOldDeduction : Nat) :
    shipSacrificeByRepair repairCost newForOldDeduction ≤ repairCost :=
  Nat.sub_le _ _

/-- 船舶未修理的牺牲金额以估计的修理费为上限。 -/
theorem ship_sacrifice_unrepaired_le_estimated_repair
    (reasonableDepreciation estimatedRepair : Nat) :
    shipSacrificeUnrepaired reasonableDepreciation estimatedRepair ≤ estimatedRepair :=
  Nat.min_le_right _ _

/-- 船舶实际全损的牺牲金额不超过完好状态下的估计价值。 -/
theorem ship_sacrifice_total_loss_le_sound_value
    (soundValue nonGARepair damagedValue : Nat) :
    shipSacrificeTotalLoss soundValue nonGARepair damagedValue ≤ soundValue := by
  unfold shipSacrificeTotalLoss
  omega

/-- 有效域上的完整公式：免付运费不超过总运费时，货物灭失的牺牲金额为
    装船时价值 + 保险费 + 总运费 − 因牺牲免付的运费。 -/
theorem cargo_sacrifice_lost_formula (shippedValue insurance totalFreight savedFreight : Nat)
    (h : savedFreight ≤ totalFreight) :
    cargoSacrificeLost shippedValue insurance totalFreight savedFreight =
      some (shippedValue + insurance + (totalFreight - savedFreight)) := by
  unfold cargoSacrificeLost
  rw [if_pos h]

/-- 越界输入处理：因牺牲免付的运费超过总运费的，函数返回 `none` 拒绝，而非截断为下限。 -/
theorem cargo_sacrifice_lost_rejects_excess (shippedValue insurance totalFreight savedFreight : Nat)
    (h : totalFreight < savedFreight) :
    cargoSacrificeLost shippedValue insurance totalFreight savedFreight = none := by
  unfold cargoSacrificeLost
  rw [if_neg (by omega : ¬ savedFreight ≤ totalFreight)]

/-- 边界：因牺牲免付运费为零（全部运费已预付且不可退）时，牺牲金额为
    装船时价值 + 保险费 + 总运费。 -/
theorem cargo_sacrifice_lost_no_saved_freight (shippedValue insurance totalFreight : Nat) :
    cargoSacrificeLost shippedValue insurance totalFreight 0 =
      some (shippedValue + insurance + totalFreight) := by
  unfold cargoSacrificeLost
  rw [if_pos (Nat.zero_le totalFreight)]
  simp

/-- 边界：因牺牲免付运费等于总运费（运费全部免付）时，牺牲金额为装船时价值 + 保险费。 -/
theorem cargo_sacrifice_lost_all_freight_saved (shippedValue insurance totalFreight : Nat) :
    cargoSacrificeLost shippedValue insurance totalFreight totalFreight =
      some (shippedValue + insurance) := by
  unfold cargoSacrificeLost
  simp

/-- 有效域内的值域界：返回值既不小于装船时价值加保险费，也不超过装船时价值加保险费加总运费。 -/
theorem cargo_sacrifice_lost_amount_range (shippedValue insurance totalFreight savedFreight : Nat)
    (h : savedFreight ≤ totalFreight) :
    ∃ value, cargoSacrificeLost shippedValue insurance totalFreight savedFreight = some value ∧
      shippedValue + insurance ≤ value ∧
        value ≤ shippedValue + insurance + totalFreight := by
  refine ⟨shippedValue + insurance + (totalFreight - savedFreight),
    cargo_sacrifice_lost_formula shippedValue insurance totalFreight savedFreight h, ?_, ?_⟩
  · omega
  · omega

/-- 有效域内的单调性：在合法范围内免付运费越多，牺牲金额不增。 -/
theorem cargo_sacrifice_lost_antitone (shippedValue insurance totalFreight savedLess savedMore : Nat)
    (h₁ : savedLess ≤ savedMore) (h₂ : savedMore ≤ totalFreight) :
    ∃ valueLess valueMore,
      cargoSacrificeLost shippedValue insurance totalFreight savedLess = some valueLess ∧
        cargoSacrificeLost shippedValue insurance totalFreight savedMore = some valueMore ∧
          valueMore ≤ valueLess := by
  refine ⟨_, _, cargo_sacrifice_lost_formula shippedValue insurance totalFreight savedLess
      (Nat.le_trans h₁ h₂),
    cargo_sacrifice_lost_formula shippedValue insurance totalFreight savedMore h₂, ?_⟩
  omega

/-- 三组对照：装船价 1000、保险费 50、总运费 100（已预付不可退）时，因牺牲免付 0、40、100
    分别得 1150、1110、1050。 -/
theorem cargo_sacrifice_lost_examples :
    cargoSacrificeLost 1000 50 100 0 = some 1150 ∧
      cargoSacrificeLost 1000 50 100 40 = some 1110 ∧
      cargoSacrificeLost 1000 50 100 100 = some 1050 := by
  decide

/-- 越界对照：上例中免付 101 或者 1000 均超过总运费 100，返回 `none` 而非截断。 -/
theorem cargo_sacrifice_lost_excess_examples :
    cargoSacrificeLost 1000 50 100 101 = none ∧
      cargoSacrificeLost 1000 50 100 1000 = none := by
  decide

/-- 货物损坏售出的牺牲金额不超过装船时价值加保险费加运费。 -/
theorem cargo_sacrifice_damaged_sold_le_gross
    (shippedValue insurance freight netProceeds : Nat) :
    cargoSacrificeDamagedSold shippedValue insurance freight netProceeds ≤
      shippedValue + insurance + freight :=
  Nat.sub_le _ _

/-- 运费牺牲金额不超过货物牺牲造成的运费损失金额。 -/
theorem freight_sacrifice_le_freight_lost (freightLost operatingExpensesSaved : Nat) :
    freightSacrifice freightLost operatingExpensesSaved ≤ freightLost :=
  Nat.sub_le _ _

/-- 本应支付的营运费用不低于运费损失时，运费牺牲金额为零。 -/
theorem freight_sacrifice_zero_when_expenses_cover (freightLost operatingExpensesSaved : Nat)
    (h : freightLost ≤ operatingExpensesSaved) :
    freightSacrifice freightLost operatingExpensesSaved = 0 := by
  unfold freightSacrifice
  omega

/-! ## 八、第二百零八条：三套共同海损分摊价值公式与分摊守恒 -/

/-- 船舶分摊价值（第一种算法）：航程终止时的完好价值减不属于共同海损的损失金额。 -/
@[legal_model]
def shipContributoryBySound (soundValue nonGALoss : Nat) : Nat :=
  soundValue - nonGALoss

/-- 船舶分摊价值（第二种算法）：航程终止时的实际价值加共同海损牺牲金额。 -/
@[legal_model]
def shipContributoryByActual (actualValue gaSacrifice : Nat) : Nat :=
  actualValue + gaSacrifice

/-- 货物分摊价值（装船时口径）：装船时价值加保险费加运费，减不属于共同海损的
    损失金额和承运人承担风险的运费。 -/
@[legal_model]
def cargoContributoryByShipped
    (shippedValue insurance freight nonGALoss freightAtCarrierRisk : Nat) : Nat :=
  shippedValue + insurance + freight - nonGALoss - freightAtCarrierRisk

/-- 货物在抵达目的港以前售出的分摊价值：出售净得金额加共同海损牺牲金额。 -/
@[legal_model]
def cargoContributoryBySale (netProceeds gaSacrifice : Nat) : Nat :=
  netProceeds + gaSacrifice

/-- 运费分摊价值：承运人承担风险并于航程终止时有权收取的运费，减共同海损事故发生后
    为完成本航程所支付的营运费用，加共同海损牺牲金额。 -/
@[legal_model]
def freightContributory
    (freightAtRiskAtEnd operatingExpensesAfterGA gaSacrifice : Nat) : Nat :=
  freightAtRiskAtEnd - operatingExpensesAfterGA + gaSacrifice

/-- 旅客的行李和私人物品，不分摊共同海损。 -/
@[legal_model]
def passengerLuggageContributory : Bool :=
  false

/-- 按完好价值口径的船舶分摊价值不超过完好价值。 -/
theorem ship_contributory_sound_le_sound (soundValue nonGALoss : Nat) :
    shipContributoryBySound soundValue nonGALoss ≤ soundValue :=
  Nat.sub_le _ _

/-- 按实际价值口径的船舶分摊价值不低于实际价值。 -/
theorem ship_contributory_actual_at_least_actual (actualValue gaSacrifice : Nat) :
    actualValue ≤ shipContributoryByActual actualValue gaSacrifice := by
  unfold shipContributoryByActual
  omega

/-- 按装船时口径的货物分摊价值不超过装船时价值加保险费加运费。 -/
theorem cargo_contributory_shipped_le_gross
    (shippedValue insurance freight nonGALoss freightAtCarrierRisk : Nat) :
    cargoContributoryByShipped shippedValue insurance freight nonGALoss freightAtCarrierRisk ≤
      shippedValue + insurance + freight := by
  unfold cargoContributoryByShipped
  omega

/-- 旅客的行李和私人物品不分摊共同海损。 -/
theorem passenger_luggage_not_contributory : passengerLuggageContributory = false := rfl

/-- 各分摊方的分摊分子表直接复用 `proRataNumerator`：分子 = 牺牲总额 × 该方分摊价值。 -/
@[legal_model]
def contributionNumerators (sacrificeTotal : Nat) (contributories : List Weighted) :
    List (Nat × Nat) :=
  proRataNumerator sacrificeTotal contributories

/-- 分摊价值总额，即分摊比例的分母。 -/
@[legal_model]
def totalContributoryValue (contributories : List Weighted) : Nat :=
  totalWeight contributories

/-- 每一分摊方按比例应分摊的金额（分母为分摊价值总额）。 -/
@[legal_model]
def contributionAmount (sacrificeTotal basis denominator : Nat) : Nat :=
  sacrificeTotal * basis / denominator

/-- **分摊的分子守恒**：各分摊方的分子之和恒等于「牺牲总额 × 分摊价值总额」，
    即分母是全体分摊价值之和、分子为牺牲总额乘各自分摊价值。 -/
theorem contribution_numerators_sum (sacrificeTotal : Nat) (contributories : List Weighted) :
    ((contributionNumerators sacrificeTotal contributories).map Prod.snd).sum =
      sacrificeTotal * totalContributoryValue contributories := by
  unfold contributionNumerators totalContributoryValue
  exact numerator_conserve sacrificeTotal contributories

/-- **分摊守恒（整除情形）**：分摊价值总额整除牺牲总额时，各分摊方按
    `contributionAmount` 换算的分摊额之和恰等于共同海损牺牲总额。
    分摊比例的分母是分摊价值总额 `totalWeight contributories`。 -/
theorem contribution_sum_eq_sacrifice_of_divides
    (sacrificeTotal : Nat) (contributories : List Weighted) (k : Nat)
    (htot : 0 < totalWeight contributories)
    (hsac : sacrificeTotal = totalWeight contributories * k) :
    ((contributories.map fun x =>
        contributionAmount sacrificeTotal x.weight (totalWeight contributories)).sum) =
      sacrificeTotal := by
  have hterm : ∀ x : Weighted,
      contributionAmount sacrificeTotal x.weight (totalWeight contributories) = k * x.weight := by
    intro x
    unfold contributionAmount
    rw [hsac, Nat.mul_assoc]
    exact Nat.mul_div_right (k * x.weight) htot
  have hmap : (contributories.map fun x =>
      contributionAmount sacrificeTotal x.weight (totalWeight contributories)) =
      contributories.map fun x => k * x.weight := by
    apply List.map_congr_left
    intro x _
    exact hterm x
  rw [hmap, mul_sum_weight]
  change k * totalWeight contributories = sacrificeTotal
  rw [hsac, Nat.mul_comm]

/-- 第208条「受益方」是否以获救为分摊前提的两种读法：`
    true` 为受益方读法（未获救货物不分摊），`false` 为按分摊价值公式参加读法。 -/
@[legal_model]
def nonSalvedCargoContributes (beneficiaryOnlyReading : Bool) : Bool :=
  !beneficiaryOnlyReading

/-- 两种读法对同一未获救货物给出相反结论，构成解释空白。 -/
theorem non_salved_cargo_readings_differ :
    nonSalvedCargoContributes true ≠ nonSalvedCargoContributes false := by
  decide

/-! ## 九、第二百零九条：未申报、谎报与低报 -/

/-- 未申报或者谎报的货物，应当参加共同海损分摊。 -/
@[legal_model]
def undeclaredCargoParticipates : Bool :=
  true

/-- 未申报或者谎报的货物，其遭受的特殊牺牲不得列入共同海损。 -/
@[legal_model]
def undeclaredCargoSacrificeAllowable : Bool :=
  false

/-- 不正当低报的，按照实际价值分摊共同海损。 -/
@[legal_model]
def underdeclaredContributoryValue (_declared actual : Nat) : Nat :=
  actual

/-- 不正当低报发生共同海损牺牲时，按照申报价值计算牺牲金额。 -/
@[legal_model]
def underdeclaredSacrificeBasis (declared _actual : Nat) : Nat :=
  declared

/-- 未申报的货物应当参加分摊。 -/
theorem undeclared_cargo_participates : undeclaredCargoParticipates = true := rfl

/-- 未申报的货物遭受的特殊牺牲不得列入共同海损。 -/
theorem undeclared_cargo_sacrifice_excluded :
    undeclaredCargoSacrificeAllowable = false := rfl

/-- 低报货物：按实际价值分摊，按申报价值计算牺牲金额。 -/
theorem underdeclared_actual_and_declared_basis (declared actual : Nat) :
    underdeclaredContributoryValue declared actual = actual ∧
      underdeclaredSacrificeBasis declared actual = declared := ⟨rfl, rfl⟩

/-! ## 十、第二百一十条：利息 -/

/-- 第二百一十条：对共同海损特殊牺牲和垫付的共同海损特殊费用应当计算利息。 -/
@[legal_model]
def interestBearing (isSpecialSacrifice isAdvance : Bool) : Bool :=
  isSpecialSacrifice || isAdvance

/-- 共同海损特殊牺牲应当计算利息。 -/
theorem special_sacrifice_bears_interest : interestBearing true false = true := rfl

/-- 垫付的共同海损特殊费用应当计算利息。 -/
theorem advance_bears_interest : interestBearing false true = true := rfl

/-! ## 十一、第二百一十一条：共同海损担保 -/

/-- 第二百一十一条：经利害关系人要求，各分摊方应当提供共同海损担保。 -/
@[legal_model]
def securityRequired (interestedPartyRequests : Bool) : Bool :=
  interestedPartyRequests

/-- 以提供保证金方式担保的，保证金交由海损理算机构以保管人名义存入银行。 -/
@[legal_model]
def depositCustodianIsAdjuster (depositInBankInAdjusterName : Bool) : Bool :=
  depositInBankInAdjusterName

/-- 保证金的提供、使用或者退还，不影响各方最终的分摊责任。 -/
@[legal_model]
def finalLiabilityAfterSecurity (finalShare _deposit : Nat) : Nat :=
  finalShare

/-- 经利害关系人要求的，应当提供共同海损担保。 -/
theorem security_required_on_request : securityRequired true = true := rfl

/-- 以保证金方式提供的，应由海损理算机构以保管人名义存入银行。 -/
theorem deposit_in_adjuster_name : depositCustodianIsAdjuster true = true := rfl

/-- 保证金的提供、使用或者退还，不改变各方最终的分摊责任。 -/
theorem security_does_not_change_final_liability (finalShare deposit : Nat) :
    finalLiabilityAfterSecurity finalShare deposit = finalShare := rfl

/-! ## 十二、第二百一十二条：理算规则的适用 -/

/-- 合同约定了理算规则的，适用合同约定的理算规则。 -/
@[legal_model]
def adjustmentRuleEffective (contractRuleAgreed : Bool) : Bool :=
  contractRuleAgreed

/-- 合同未约定理算规则的，适用本章的规定。 -/
@[legal_model]
def chapterRuleApplies (contractRuleAgreed : Bool) : Bool :=
  !contractRuleAgreed

/-- 合同约定了理算规则的，合同规则优先适用。 -/
theorem contract_rule_prevails : adjustmentRuleEffective true = true := rfl

/-- 合同未约定的，本章规定补充适用。 -/
theorem chapter_rule_without_contract : chapterRuleApplies false = true := rfl

/-- 合同约定了理算规则的，本章规定不适用。 -/
theorem contract_rule_excludes_chapter : chapterRuleApplies true = false := rfl

/-! ## 十三、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百零二条原文与版本定位（主法源）。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 202, "0"⟩
  quotation := "共同海损，是指在同一海上航程中，船舶、货物和其他财产遭遇共同危险，为了共同安全，有意合理地采取措施所直接造成的特殊牺牲、支付的特殊费用。\n在航程中或者在航程结束后发生的船舶或者货物因迟延所造成的损失，包括船期损失和行市损失以及其他间接损失，均不得列入共同海损。\n同一海上航程中的船舶、货物或者其他财产泄漏污染物造成的损失或者支付的费用，不得列入共同海损。"

/-- 第二百零三条原文：避难港、避难地点或者驶回装货港口、装货地点的额外费用列入共同海损。 -/
@[legal_source] def statuteText203 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 203, "0"⟩
  quotation := "船舶因发生意外、牺牲或者其他特殊情况而损坏时，为了安全完成本航程，驶入避难港口、避难地点或者驶回装货港口、装货地点进行必要的修理，在该港口或者地点额外停留期间所支付的港口费，船员工资、给养，船舶所消耗的燃料、物料，为修理而卸载、储存、重装或者搬移船上货物、燃料、物料以及其他财产所造成的损失、支付的费用，应当列入共同海损。"

/-- 第二百零四条原文：代替费用及其上限。 -/
@[legal_source] def statuteText204 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 204, "0"⟩
  quotation := "为代替可以列为共同海损的特殊费用而支付的额外费用，可以作为代替费用列入共同海损；但是，列入共同海损的代替费用的金额，不得超过被代替的共同海损的特殊费用。"

/-- 第二百零五条原文：提出共同海损分摊请求一方的举证责任。 -/
@[legal_source] def statuteText205 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 205, "0"⟩
  quotation := "提出共同海损分摊请求的一方应当承担举证责任，证明其损失应当列入共同海损。"

/-- 第二百零六条原文：过错与共同海损分摊请求权。 -/
@[legal_source] def statuteText206 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 206, "0"⟩
  quotation := "引起共同海损特殊牺牲、特殊费用的事故，可能是由航程中一方的过错造成的，不影响该方要求分摊共同海损的权利；但是，非过错方或者过错方可以就此项过错提出赔偿请求或者进行抗辩。"

/-- 第二百零七条原文：船舶、货物和运费的共同海损牺牲金额。 -/
@[legal_source] def statuteText207 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 207, "0"⟩
  quotation := "船舶、货物和运费的共同海损牺牲的金额，按照下列规定确定：\n（一）船舶共同海损牺牲的金额，按照实际支付的合理修理费，减除合理的以新换旧的扣减额计算。船舶尚未修理的，按照牺牲造成的合理贬值计算，但是不得超过估计的修理费。\n船舶发生实际全损或者修理费用超过修复后的船舶价值的，共同海损牺牲金额按照该船舶在完好状态下的估计价值，减除不属于共同海损损坏的估计的修理费和该船舶受损后的价值的余额计算。\n（二）货物共同海损牺牲的金额，货物灭失的，按照货物在装船时的价值加保险费加运费，减除由于牺牲无需支付的运费计算。货物损坏，在就损坏程度达成协议前售出的，按照货物在装船时的价值加保险费加运费，与出售货物净得的差额计算。\n（三）运费共同海损牺牲的金额，按照货物遭受牺牲造成的运费的损失金额，减除为取得该项运费本应支付，但是由于牺牲无需支付的营运费用计算。"

/-- 第二百零八条原文：共同海损分摊价值与分摊。 -/
@[legal_source] def statuteText208 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 208, "0"⟩
  quotation := "共同海损应当由受益方按照各自的分摊价值的比例分摊。\n船舶、货物和运费的共同海损分摊价值，分别按照下列规定确定：\n（一）船舶共同海损分摊价值，按照船舶在航程终止时的完好价值，减除不属于共同海损的损失金额计算，或者按照船舶在航程终止时的实际价值，加上共同海损牺牲的金额计算。\n（二）货物共同海损分摊价值，按照货物在装船时的价值加保险费加运费，减除不属于共同海损的损失金额和承运人承担风险的运费计算。货物在抵达目的港以前售出的，按照出售净得金额，加上共同海损牺牲的金额计算。\n旅客的行李和私人物品，不分摊共同海损。\n（三）运费分摊价值，按照承运人承担风险并于航程终止时有权收取的运费，减除为取得该项运费而在共同海损事故发生后，为完成本航程所支付的营运费用，加上共同海损牺牲的金额计算。"

/-- 第二百零九条原文：未申报、谎报与不正当低报货物的分摊与牺牲。 -/
@[legal_source] def statuteText209 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 209, "0"⟩
  quotation := "未申报的货物或者谎报的货物，应当参加共同海损分摊；其遭受的特殊牺牲，不得列入共同海损。\n不正当地以低于货物实际价值作为申报价值的，按照实际价值分摊共同海损；发生共同海损牺牲时，按照申报价值计算牺牲金额。"

/-- 第二百一十条原文：共同海损特殊牺牲与垫付费用的利息。 -/
@[legal_source] def statuteText210 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 210, "0"⟩
  quotation := "对共同海损特殊牺牲和垫付的共同海损特殊费用，应当计算利息。"

/-- 第二百一十一条原文：共同海损担保与保证金。 -/
@[legal_source] def statuteText211 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 211, "0"⟩
  quotation := "经利害关系人要求，各分摊方应当提供共同海损担保。\n以提供保证金方式进行共同海损担保的，保证金应当交由海损理算机构以保管人名义存入银行。\n保证金的提供、使用或者退还，不影响各方最终的分摊责任。"

/-- 第二百一十二条原文：共同海损理算规则的适用顺序。 -/
@[legal_source] def statuteText212 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 212, "0"⟩
  quotation := "共同海损理算，适用合同约定的理算规则；合同未约定的，适用本章的规定。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, qualifiesAsGeneralAverage, excludedFromGeneralAverage,
   allowable, portOfRefugeExpensesAllowable, portOfRefugeItems, substitutedExpense,
   substitutionAllowed, burdenOfProofOnClaimant, allowableOnlyIfProven,
   gaContributionRightPreserved, faultDefencesAvailable, shipSacrificeByRepair,
   shipSacrificeUnrepaired, shipSacrificeTotalLoss, cargoSacrificeLost,
   cargoSacrificeDamagedSold, freightSacrifice, shipContributoryBySound,
   shipContributoryByActual, cargoContributoryByShipped, cargoContributoryBySale,
   freightContributory, passengerLuggageContributory, contributionNumerators,
   totalContributoryValue, contributionAmount, nonSalvedCargoContributes,
   undeclaredCargoParticipates, undeclaredCargoSacrificeAllowable,
   underdeclaredContributoryValue, underdeclaredSacrificeBasis, interestBearing,
   securityRequired, depositCustodianIsAdjuster, finalLiabilityAfterSecurity,
   adjustmentRuleEffective, chapterRuleApplies)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十章共同海损（第二百零二至二百一十二条）：共同海损的六项构成要件与迟延、间接损失、污染物损失费用排除，allowable 谓词，避难港费用三要件与四项费用，代替费用不超过被代替特殊费用（min 上限），提出分摊请求一方的举证责任，过错不影响分摊请求权但可就过错请求赔偿或者抗辩，船舶、货物、运费三套共同海损牺牲金额公式（货物灭失分开输入总运费与因牺牲免付的运费，牺牲金额为装船时价值加保险费加总运费减因牺牲免付的运费；免付不得超过总运费，越界返回 none 拒绝，三组对照 1150、1110、1050），船舶、货物、运费三套分摊价值公式与旅客行李、私人物品不分摊，各分摊方按分摊价值占分摊价值总额比例分摊且分子之和等于牺牲总额乘分摊价值总额，分摊价值总额整除牺牲总额时分摊额之和恰等于牺牲总额，未申报、谎报、不正当低报货物的分摊与牺牲计算，共同海损牺牲与垫付费用的利息，共同海损担保与保证金不影响最终分摊责任，合同约定理算规则优先、无约定适用本章"
      scopeNote := "覆盖第二百零二至二百一十二条共 11 条。第207条三套牺牲金额与第208条三套分摊价值分别建模；第208条「受益方」是否以获救为分摊前提登记为解释空白（nonSalvedCargoContributes 二读法）；第207条以新换旧扣减额、第210条利率与计息期间、第209条认定与举证、第203条其他特殊情况外延均属外部事实或者解释空白"
      supporting :=
        [⟨statuteText203, .relatedProvision, "第二百零三条提供避难港额外费用三要件与四项费用"⟩,
         ⟨statuteText204, .relatedProvision, "第二百零四条提供代替费用不得超过被代替特殊费用的上限"⟩,
         ⟨statuteText205, .relatedProvision, "第二百零五条提供提出分摊请求一方的举证责任"⟩,
         ⟨statuteText206, .relatedProvision, "第二百零六条提供过错不影响分摊请求权与过错赔偿请求、抗辩"⟩,
         ⟨statuteText207, .relatedProvision, "第二百零七条提供船舶、货物、运费三套共同海损牺牲金额公式"⟩,
         ⟨statuteText208, .relatedProvision, "第二百零八条提供船舶、货物、运费三套分摊价值公式、按比例分摊与旅客行李私人物品不分摊"⟩,
         ⟨statuteText209, .relatedProvision, "第二百零九条提供未申报、谎报与不正当低报货物的分摊与牺牲计算"⟩,
         ⟨statuteText210, .relatedProvision, "第二百一十条提供共同海损特殊牺牲和垫付费用的利息"⟩,
         ⟨statuteText211, .relatedProvision, "第二百一十一条提供共同海损担保、保证金存管与不影响最终分摊责任"⟩,
         ⟨statuteText212, .relatedProvision, "第二百一十二条提供合同约定理算规则优先与本章补充适用"⟩]
      assumptions := ["金额以同一计量单位的自然数记录，比例为整数百分比，除法为 Nat 整除", "第202条六项构成要件以布尔合取建模，迟延、间接损失、污染物损失费用以三项析取排除", "第204条代替费用上限取 min 额外费用 被代替特殊费用", "第207条货物灭失牺牲金额分开输入总运费与因牺牲免付的运费，不将二者相减抵销；因牺牲免付的运费不得超过总运费，越界返回 none 拒绝而非截断", "第208条分摊比例的分母是分摊价值总额（totalWeight 的和），分子是牺牲总额乘各分摊价值；整除时各分摊额之和等于牺牲总额", "第208条「受益方」与未获救货物的关系保留两种读法，登记为解释空白", "第210条只记录应当计息，不建利率与计息期间公式"]
      externalFacts := ["是否同一海上航程、是否遭遇共同危险、是否为了共同安全、是否有意且合理地采取措施、是否直接造成特殊牺牲或者特殊费用", "是否属于迟延损失、船期损失、行市损失、其他间接损失、污染物造成的损失或者费用", "船舶是否因意外、牺牲或者其他特殊情况损坏、是否为了安全完成本航程、是否进行必要修理", "实际支付额外费用与被代替共同海损特殊费用的数额、被代替费用是否可以列为共同海损", "提出分摊请求的一方是否证明其损失应当列入共同海损", "事故是否可能由航程中一方的过错造成、是否存在非过错方与过错方的赔偿请求或者抗辩", "实际支付的合理修理费、以新换旧的合理扣减额、合理贬值、估计修理费、完好状态估计价值、不属于共同海损损坏的估计修理费、受损后的价值", "装船时价值、保险费、总运费、因牺牲无需支付（免付）的运费、已预付且不可退的运费归属、出售货物净得、运费损失金额与本应支付但因牺牲无需支付的营运费用", "航程终止时的完好价值、不属于共同海损的损失金额、实际价值、共同海损牺牲金额、承运人承担风险的运费", "货物是否在抵达目的港以前售出、出售净得金额、旅客行李与私人物品", "是否未申报、是否谎报、是否不正当低报、申报价值与实际价值", "利害关系人是否要求担保、是否以保证金方式提供、是否存入银行、最终分摊责任", "合同是否约定理算规则"]
      }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage
