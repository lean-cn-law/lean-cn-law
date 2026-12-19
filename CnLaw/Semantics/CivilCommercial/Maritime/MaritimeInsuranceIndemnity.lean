import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity — 海上保险赔偿与给付

来源：`corpus/maritime_law.md` 第十三章后半「保险人的责任」与「保险标的的损失和委付」「保险
赔偿的支付」第三节至第六节，第二百六十三至二百八十二条，共 20 条。

## 一、损失三分（第二百七十一至二百七十三条）

1. 实际全损：灭失、受到严重损坏完全失去原有形体或者效用、不能再归被保险人拥有（第 271 条）；
   船舶失踪满六十日视为实际全损（第 274 条）。
2. 推定全损：实际全损已经不可避免，或者避免实际全损所需费用**超过**保险价值；货物还须加上
   继续运抵目的地的费用后超过保险价值（第 272 条）。临界点用严格大于承载：费用恰好等于保险
   价值且实际全损并非不可避免时，不构成推定全损。
3. 部分损失：不属于实际全损和推定全损的损失（第 273 条）。`classifyLoss` 以实际全损优先，
   给出三分的单一分类。

## 二、赔偿与给付（第二百六十三至二百七十条）

1. 及时支付（第 263 条）；赔偿以保险金额为限，不足额保险的部分损失按保险金额与保险价值的
   比例承担（第 264 条）。
2. 多次事故累积（第 265 条）：每次事故分别以有效保险金额为限，各次赔付之和可以超过保险
   金额；但部分损失后未经修复又发生全部损失的，按全部损失赔偿，不叠加先前的部分损失。
3. 施救、检验、估价与遵照特别通知的费用在损失赔偿之外另行支付，自身以相当于保险金额的
   数额为限，不足额保险时按比例（第 266 条）。
4. 共同海损分摊不足额时按保险金额与共同海损分摊价值的比例赔偿（第 267 条）。
5. 故意造成的损失不赔（第 268 条）；货物与船舶的法定除外原因及「合同另有约定」的优先
   适用（第 269、270 条），运费保险适用船舶保险的规定。

## 三、委付（第二百七十五、二百七十六条）

推定全损且被保险人要求按全部损失赔偿的，应当在合理时间内委付保险标的；委付不得附任何
条件，保险人接受后不得撤回；保险人未在合理时间内通知是否接受的视为不接受。接受委付后，
被保险人对委付财产的全部权利和义务转移给保险人。

## 四、代位与第三人赔偿（第二百七十七至二百八十条）

1. 保险人支付赔偿前可以要求被保险人提供证明和资料（第 277 条）。
2. 第三人造成的责任范围内损失，被保险人向第三人要求赔偿的权利自保险人支付赔偿之日起
   相应转移给保险人，并以赔付金额为限（第 278 条）。这是**代位**，转移的是对第三人的
   赔偿请求权；与委付转移标的物本身的权利义务不同。
3. 被保险人未经同意放弃权利或者因过错致使保险人不能行使追偿权的，保险人可以相应扣减赔偿
   （第 279 条）；保险人可以扣减被保险人已经从第三人取得的赔偿，从第三人取得的赔偿超过
   其支付的赔偿时，超过部分退还被保险人（第 280 条）。

## 五、保险人放弃权利与全损后的权利取得（第二百八十一、二百八十二条）

保险人可以放弃对保险标的的权利、全额支付合同约定的保险赔偿以解除对标的的义务，并应在
收到赔偿损失通知之日起七日内通知；被保险人收到通知前为防止或者减少损失支付的合理费用
由保险人偿还（第 281 条）。除第 281 条情形外，全损且支付全部保险金额时取得对保险标的的
全部权利；不足额保险时按保险金额与保险价值的比例取得部分权利（第 282 条）。

## 六、建模边界

金额、保险价值与费用均以「分」计的 Nat 整数记录，比例赔付用 Nat 除法表达，不引入舍入。
修复费用、检验费用、扣减额等数值只作为输入参数；是否故意、是否适航、是否知道、是否在
合理时间内通知等属外部认定的事实，以 Bool 承载，不展开证明。第 265 条多次事故的累积分
母「保险金额」以有效保险金额为准（衔接第 244 条 `effectiveInsuredAmount`），未在每次
事故上再重复展开第 264 条的不足额比例。
-/


namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity

open CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract

/-! ## 一、条文覆盖与章数核算 -/

/-- 本模块覆盖的条文数：海商法第十三章后半共二十条（第二百六十三至二百八十二条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 20

/-- 第十三章后半共二十条。 -/
theorem chapter_article_count : chapterArticleCount = 20 := rfl

/-- 条号是否落在本模块覆盖的第二百六十三至二百八十二条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (263 ≤ n ∧ n ≤ 282)

/-- 边界：第二百六十三条在覆盖内。 -/
theorem article_263_covered : coveredArticle 263 = true := by decide

/-- 边界：第二百八十二条在覆盖内。 -/
theorem article_282_covered : coveredArticle 282 = true := by decide

/-! ## 二、第二百六十三条：保险事故后的及时支付 -/

/-- 第二百六十三条：发生海上保险事故造成损失后，保险人有及时支付保险赔偿的义务。
    `coveredLoss` 为损失属于保险责任范围的事实输入。 -/
@[legal_model]
def insurerPromptPaymentDuty (coveredLoss : Bool) : Bool := coveredLoss

/-- 属于保险责任范围的损失触发及时支付义务，不属于的则不触发。 -/
theorem covered_loss_triggers_prompt_payment :
    insurerPromptPaymentDuty true = true ∧ insurerPromptPaymentDuty false = false := by
  decide

/-! ## 三、第二百六十四条：赔偿上限与不足额比例 -/

/-- 第二百六十四条第二句：不足额保险时部分损失按保险金额与保险价值的比例赔偿；保险金额
    达到或者超过保险价值时按损失额赔偿但以有效保险金额为限。比例部分以 `Nat` 除法承载，
    不足额时 `loss * sumInsured / insurableValue`，再以 `sumInsured` 封顶。 -/
@[legal_model]
def partialLossPayable (loss sumInsured insurableValue : Nat) : Nat :=
  if sumInsured ≤ insurableValue then
    min (loss * sumInsured / insurableValue) sumInsured
  else
    min loss insurableValue

/-- 全部损失按有效保险金额赔偿（与第二百四十四条有效保险金额衔接）。 -/
@[legal_model]
def totalLossPayable (sumInsured insurableValue : Nat) : Nat :=
  effectiveInsuredAmount sumInsured insurableValue

/-- 第二百六十四条的单次事故赔偿额：全损赔有效保险金额，部分损失按不足额比例或者以有效
    保险金额封顶。 -/
@[legal_model]
def lossIndemnity (loss sumInsured insurableValue : Nat) (totalLoss : Bool) : Nat :=
  if totalLoss then totalLossPayable sumInsured insurableValue
  else partialLossPayable loss sumInsured insurableValue

/-- **赔偿上限**：无论全损还是部分损失，保险人赔偿均不超过保险金额；不足额时的比例赔付与
    超额保险的截断一并由该不等式涵盖。 -/
theorem loss_indemnity_le_sum_insured (loss sumInsured insurableValue : Nat)
    (totalLoss : Bool) :
    lossIndemnity loss sumInsured insurableValue totalLoss ≤ sumInsured := by
  unfold lossIndemnity totalLossPayable partialLossPayable effectiveInsuredAmount
  by_cases h : totalLoss = true
  · simp [h]
    exact Nat.min_le_left sumInsured insurableValue
  · simp [h]
    by_cases h2 : sumInsured ≤ insurableValue
    · simp [h2]
      exact Nat.min_le_right _ _
    · simp [h2]
      have hlt : insurableValue < sumInsured := Nat.lt_of_not_le h2
      exact Nat.le_trans (Nat.min_le_right loss insurableValue) (Nat.le_of_lt hlt)

/-- 不足额保险下，部分损失的按比例赔付不超过损失本身。 -/
theorem proportional_partial_payable_le_loss (loss sumInsured insurableValue : Nat)
    (h : sumInsured ≤ insurableValue) :
    partialLossPayable loss sumInsured insurableValue ≤ loss := by
  unfold partialLossPayable
  by_cases hv : insurableValue = 0
  · subst hv
    have ha : sumInsured = 0 := by omega
    subst ha
    simp
  · have hvpos : 0 < insurableValue := Nat.pos_of_ne_zero hv
    simp [h]
    have hmul : loss * sumInsured ≤ loss * insurableValue := Nat.mul_le_mul_left loss h
    have hdiv : loss * sumInsured / insurableValue ≤ loss * insurableValue / insurableValue :=
      Nat.div_le_div_right hmul
    rw [Nat.mul_div_cancel loss hvpos] at hdiv
    exact Nat.le_trans (Nat.min_le_left _ _) hdiv

/-- 足额保险且损失不超过保险金额时，部分损失按实际损失赔偿。 -/
theorem full_insurance_partial_loss_recovery (loss amount : Nat) (h : 0 < amount)
    (hl : loss ≤ amount) :
    partialLossPayable loss amount amount = loss := by
  unfold partialLossPayable
  simp [Nat.mul_div_cancel loss h, Nat.min_eq_left hl]

/-! ## 四、第二百六十五条：多次事故的累积 --/

/-- 第 265 条每次事故的赔偿额：以有效保险金额为限，各次事故分别计算。 -/
@[legal_model]
def perAccidentPayable (loss sumInsured insurableValue : Nat) : Nat :=
  min loss (effectiveInsuredAmount sumInsured insurableValue)

/-- 同一保单期间内多次事故的累计赔偿：各次事故赔付之和，不设保单期间总额上限。 -/
@[legal_model]
def aggregateAccidentPayable (losses : List Nat) (sumInsured insurableValue : Nat) : Nat :=
  (losses.map (fun l => perAccidentPayable l sumInsured insurableValue)).sum

/-- 第 265 条的例外：部分损失后未经修复又发生全部损失的，按全部损失赔偿；其余情形按各次
    事故赔付累加。布尔输入记录「先前部分损失未修复」与「新事故为全部损失」。 -/
@[legal_model]
def successiveAccidentPayable (priorLosses : List Nat) (newLoss : Nat)
    (sumInsured insurableValue : Nat) (priorPartialUnrepaired : Bool)
    (newIsTotalLoss : Bool) : Nat :=
  if priorPartialUnrepaired && newIsTotalLoss then
    effectiveInsuredAmount sumInsured insurableValue
  else
    priorLosses.sum + perAccidentPayable newLoss sumInsured insurableValue

/-- 多次事故的累计赔偿可以超过保险金额：两次各 80 的损失、保险金额 100，合计赔付 160。 -/
theorem aggregate_can_exceed_sum_insured :
    aggregateAccidentPayable [80, 80] 100 100 = 160 ∧ 100 < 160 := by
  decide

/-- 部分损失后未经修复又发生全部损失的，按全部损失赔偿，不叠加先前部分损失。 -/
theorem unrepaired_partial_then_total_loss_pays_total (priorLosses : List Nat) (newLoss : Nat)
    (sumInsured insurableValue : Nat) :
    successiveAccidentPayable priorLosses newLoss sumInsured insurableValue true true =
      effectiveInsuredAmount sumInsured insurableValue := by
  simp [successiveAccidentPayable]

/-! ## 五、第二百六十六条：施救、检验、估价与特别通知费用 --/

/-- 第 266 条：施救、检验、估价与执行特别通知的费用在损失赔偿之外另行支付。足额时以保险
    金额为限，不足额时按保险金额与保险价值的比例支付，并同样以有效保险金额封顶。 -/
@[legal_model]
def sueAndLabourPayable (expense sumInsured insurableValue : Nat) : Nat :=
  let cap := effectiveInsuredAmount sumInsured insurableValue
  if sumInsured ≤ insurableValue then
    min (expense * sumInsured / insurableValue) cap
  else
    min expense cap

/-- 损失赔偿加上另行支付的费用：费用支付不以损失赔偿额为限，两者相加构成被保险人可得的
    总给付。 -/
@[legal_model]
def totalRecoveryWithExpenses (indemnity expense sumInsured insurableValue : Nat) : Nat :=
  indemnity + sueAndLabourPayable expense sumInsured insurableValue

/-- 第 266 条第二款：费用支付本身以相当于有效保险金额的数额为限。 -/
theorem sue_and_labour_le_cap (expense sumInsured insurableValue : Nat) :
    sueAndLabourPayable expense sumInsured insurableValue ≤
      effectiveInsuredAmount sumInsured insurableValue := by
  unfold sueAndLabourPayable
  by_cases h : sumInsured ≤ insurableValue
  · simp only [h, ite_true]
    exact Nat.min_le_right _ _
  · simp only [h, ite_false]
    exact Nat.min_le_right _ _

/-- 足额保险且费用不超过保险金额时，费用在损失赔偿之外另行全额支付：全损赔 100、费用 50
    时合计 150，费用不挤占损失赔偿额度。 -/
theorem sue_and_labour_paid_in_addition (expense amount : Nat) (h : 0 < amount)
    (he : expense ≤ amount) :
    totalRecoveryWithExpenses amount expense amount amount = amount + expense := by
  unfold totalRecoveryWithExpenses sueAndLabourPayable effectiveInsuredAmount
  simp [Nat.mul_div_cancel expense h, Nat.min_eq_left he]

/-- 损失赔偿与费用另行支付合计可以超过保险金额：全损赔 100、施救费 50，合计 150。 -/
theorem sue_and_labour_expense_can_exceed_indemnity :
    totalRecoveryWithExpenses 100 50 100 100 = 150 ∧ 100 < 150 := by
  decide

/-! ## 六、第二百六十七条：共同海损分摊的不足额比例 --/

/-- 第 267 条：保险金额低于共同海损分摊价值时，按保险金额与共同海损分摊价值的比例赔偿
    共同海损分摊；等于或者高于分摊价值时全额赔偿分摊额。 -/
@[legal_model]
def generalAveragePayable (contribution sumInsured contributionValue : Nat) : Nat :=
  if sumInsured < contributionValue then
    contribution * sumInsured / contributionValue
  else
    contribution

/-- 保险金额不低于共同海损分摊价值时，保险人全额赔偿共同海损分摊。 -/
theorem general_average_full_insurance_pays_full (contribution sumInsured contributionValue : Nat)
    (h : contributionValue ≤ sumInsured) :
    generalAveragePayable contribution sumInsured contributionValue = contribution := by
  unfold generalAveragePayable
  simp [Nat.not_lt.mpr h]

/-- 保险金额低于共同海损分摊价值时，按保险金额与分摊价值的比例赔偿，且不超过分摊额。 -/
theorem general_average_under_insurance_proportional (contribution sumInsured
    contributionValue : Nat) (h : sumInsured < contributionValue) :
    generalAveragePayable contribution sumInsured contributionValue =
        contribution * sumInsured / contributionValue ∧
      generalAveragePayable contribution sumInsured contributionValue ≤ contribution := by
  have hv : 0 < contributionValue := Nat.lt_of_le_of_lt (Nat.zero_le sumInsured) h
  have hmul : contribution * sumInsured ≤ contribution * contributionValue :=
    Nat.mul_le_mul_left contribution (Nat.le_of_lt h)
  have hdiv : contribution * sumInsured / contributionValue ≤
      contribution * contributionValue / contributionValue := Nat.div_le_div_right hmul
  rw [Nat.mul_div_cancel contribution hv] at hdiv
  constructor
  · simp [generalAveragePayable, h]
  · simp [generalAveragePayable, h]
    exact hdiv

/-! ## 七、第二百六十八条：被保险人故意造成的损失 --/

/-- 第 268 条：被保险人故意造成的损失，保险人不承担赔偿责任。 -/
@[legal_model]
def insurerLiableForIntentionalLoss (intentional : Bool) : Bool := !intentional

/-- 故意造成的损失不赔；非故意造成的损失不属于本条免责。 -/
theorem intentional_loss_not_paid :
    insurerLiableForIntentionalLoss true = false ∧
      insurerLiableForIntentionalLoss false = true := by decide

/-! ## 八、第二百六十九条：货物损失的法定除外原因 --/

/-- 第 269 条列举的货物损失除外原因：航行迟延、交货迟延或者行市变化；货物的自然损耗、
    本身的缺陷和自然特性；包装不当。 -/
@[legal_model]
def cargoExcludedByStatute (delay marketChange naturalWear inherentDefect naturalCharacteristic
    unsuitablePacking : Bool) : Bool :=
  delay || marketChange || naturalWear || inherentDefect || naturalCharacteristic ||
    unsuitablePacking

/-- 第 269 条货物损失责任：合同没有相反约定且属于法定除外原因时不赔，否则赔偿。 -/
@[legal_model]
def insurerLiableForCargoLoss (statutoryExclusion : Bool) (agreementOtherwise : Bool) : Bool :=
  agreementOtherwise || !statutoryExclusion

/-- 没有相反约定时，六类法定原因各自单独出现均使保险人免责。 -/
theorem cargo_statutory_exclusions :
    insurerLiableForCargoLoss (cargoExcludedByStatute true false false false false false) false =
        false ∧
      insurerLiableForCargoLoss (cargoExcludedByStatute false true false false false false)
          false = false ∧
      insurerLiableForCargoLoss (cargoExcludedByStatute false false true false false false)
          false = false ∧
      insurerLiableForCargoLoss (cargoExcludedByStatute false false false true false false)
          false = false ∧
      insurerLiableForCargoLoss (cargoExcludedByStatute false false false false true false)
          false = false ∧
      insurerLiableForCargoLoss (cargoExcludedByStatute false false false false false true)
          false = false := by
  decide

/-- 第 269 条「除合同另有约定外」：合同另有约定时，即使属于法定除外原因，保险人仍承担赔偿
    责任（约定优先）。 -/
theorem cargo_agreement_overrides_exclusions :
    insurerLiableForCargoLoss
        (cargoExcludedByStatute true true true true true true) true = true := by
  decide

/-! ## 九、第二百七十条：船舶损失与运费保险的除外责任 --/

/-- 第 270 条第一项：船舶开航时不适航不赔；但在定期保险中被保险人不知道且不应当知道的
    除外。 -/
@[legal_model]
def unseaworthinessExcluded (unseaworthy timePolicy insuredKnewOrOught : Bool) : Bool :=
  unseaworthy && !(timePolicy && !insuredKnewOrOught)

/-- 第 270 条船舶损失的法定除外：不适航（含定期保险善意例外）或者自然磨损、锈蚀。 -/
@[legal_model]
def shipExcludedByStatute (unseaworthiness naturalWearOrRust timePolicy
    insuredKnewOrOught : Bool) : Bool :=
  unseaworthinessExcluded unseaworthiness timePolicy insuredKnewOrOught || naturalWearOrRust

/-- 第 270 条船舶损失责任：合同没有相反约定且属于法定除外原因时不赔。 -/
@[legal_model]
def insurerLiableForShipLoss (statutoryExclusion : Bool) (agreementOtherwise : Bool) : Bool :=
  agreementOtherwise || !statutoryExclusion

/-- 第 270 条第三款：运费保险适用船舶保险的前款规定。 -/
@[legal_model]
def insurerLiableForFreightLoss (unseaworthiness naturalWearOrRust timePolicy insuredKnewOrOught
    agreementOtherwise : Bool) : Bool :=
  insurerLiableForShipLoss
    (shipExcludedByStatute unseaworthiness naturalWearOrRust timePolicy insuredKnewOrOught)
    agreementOtherwise

/-- 不适航的免责与定期保险善意例外：航次保险不适航即免责；定期保险中投保人知道或者应当
    知道的不适航仍免责，不知道且不应当知道的则不在本条免责。 -/
theorem unseaworthiness_exclusion_and_time_policy_exception :
    shipExcludedByStatute true false false false = true ∧
      shipExcludedByStatute true false true true = true ∧
      shipExcludedByStatute true false true false = false := by
  decide

/-- 船舶自然磨损或者锈蚀不赔。 -/
theorem ship_natural_wear_or_rust_excluded :
    shipExcludedByStatute false true false false = true := by decide

/-- 运费保险与船舶保险适用同一除外规则。 -/
theorem freight_insurance_applies_ship_exclusion_rule (unseaworthiness naturalWearOrRust timePolicy
    insuredKnewOrOught agreementOtherwise : Bool) :
    insurerLiableForFreightLoss unseaworthiness naturalWearOrRust timePolicy insuredKnewOrOught
        agreementOtherwise =
      insurerLiableForShipLoss
        (shipExcludedByStatute unseaworthiness naturalWearOrRust timePolicy insuredKnewOrOught)
        agreementOtherwise := rfl

/-! ## 十、第二百七十一至二百七十四条：损失三分 --/

/-- 第 271 条实际全损的三种情形：灭失；受到严重损坏完全失去原有形体、效用；不能再归被
    保险人所拥有。 -/
@[legal_model]
def isActualTotalLoss (lost destroyedInFormOrUtility noLongerOwned : Bool) : Bool :=
  lost || destroyedInFormOrUtility || noLongerOwned

/-- 第 272 条船舶推定全损：实际全损已经不可避免，或者避免实际全损所需费用超过保险价值。
    费用不超过保险价值（含恰好等于）且并非不可避免时不构成推定全损。 -/
@[legal_model]
def shipConstructiveTotalLoss (inevitable : Bool) (avoidCost insurableValue : Nat) : Bool :=
  inevitable || decide (insurableValue < avoidCost)

/-- 第 272 条货物推定全损：实际全损已经不可避免，或者避免实际全损所需费用与继续将货物
    运抵目的地的费用之和超过保险价值。费用之和不超过保险价值（含恰好等于）时不构成。 -/
@[legal_model]
def cargoConstructiveTotalLoss (inevitable : Bool) (avoidCost forwardingCost
    insurableValue : Nat) : Bool :=
  inevitable || decide (insurableValue < avoidCost + forwardingCost)

/-- 第 273 条部分损失：不属于实际全损和推定全损的损失。 -/
@[legal_model]
def isPartialLoss (actual constructive : Bool) : Bool :=
  !actual && !constructive

/-- 损失三分的枚举载体。 -/
@[legal_auxiliary "第二百七十三条损失三分的枚举载体，本身不作出法律判断"]
inductive LossKind where
  | actualTotal
  | constructiveTotal
  | partialLoss
  deriving DecidableEq, Repr

/-- 损失分类：实际全损优先，其次推定全损，其余为部分损失。 -/
@[legal_model]
def classifyLoss (actual constructive : Bool) : LossKind :=
  if actual then .actualTotal
  else if constructive then .constructiveTotal
  else .partialLoss

/-- 实际全损的三种情形穷尽列举。 -/
theorem actual_total_loss_three_causes :
    isActualTotalLoss true false false = true ∧
      isActualTotalLoss false true false = true ∧
      isActualTotalLoss false false true = true ∧
      isActualTotalLoss false false false = false := by decide

/-- **推定全损的临界判据（船舶）**：修复费用恰好等于保险价值时为假，超过保险价值 1 分即为
    真。条文用「超过」，临界点站在「不构成推定全损」一侧。 -/
theorem ship_constructive_total_loss_boundary_strict (insurableValue : Nat) :
    shipConstructiveTotalLoss false insurableValue insurableValue = false ∧
      shipConstructiveTotalLoss false (insurableValue + 1) insurableValue = true := by
  unfold shipConstructiveTotalLoss
  simp

/-- **推定全损的临界判据（货物）**：避免全损费用与续运费用之和恰好等于保险价值时为假，
    超过 1 分即为真。 -/
theorem cargo_constructive_total_loss_boundary_strict (insurableValue : Nat) :
    cargoConstructiveTotalLoss false insurableValue 0 insurableValue = false ∧
      cargoConstructiveTotalLoss false (insurableValue + 1) 0 insurableValue = true := by
  unfold cargoConstructiveTotalLoss
  simp

/-- 实际全损已经不可避免时直接构成推定全损，不论修复费用多少。 -/
theorem constructive_total_loss_when_inevitable :
    shipConstructiveTotalLoss true 0 0 = true ∧
      cargoConstructiveTotalLoss true 0 0 0 = true := by decide

/-- 部分损失当且仅当既非实际全损亦非推定全损。 -/
theorem partial_loss_iff_not_total (actual constructive : Bool) :
    isPartialLoss actual constructive = true ↔ actual = false ∧ constructive = false := by
  cases actual <;> cases constructive <;> decide

/-- 任何事实组合都能归入实际全损、推定全损、部分损失三者之一（三分穷尽）。 -/
theorem loss_kind_exhaustive (actual constructive : Bool) :
    classifyLoss actual constructive = .actualTotal ∨
      classifyLoss actual constructive = .constructiveTotal ∨
      classifyLoss actual constructive = .partialLoss := by
  cases actual <;> cases constructive <;> simp [classifyLoss]

/-- 第 274 条船舶失踪：合理时间内未抵达目的地、满六十日仍无消息，除合同另有约定外视为
    实际全损。`daysMissing` 为满六十日之后的月日数输入。 -/
@[legal_model]
def missingVesselDeemedActualTotalLoss (daysMissing : Nat) (agreementOtherwise : Bool) : Bool :=
  !agreementOtherwise && decide (60 ≤ daysMissing)

/-- 满六十日仍无消息且合同没有相反约定的，视为实际全损。 -/
theorem missing_sixty_days_deemed_actual_total_loss :
    missingVesselDeemedActualTotalLoss 60 false = true ∧
      missingVesselDeemedActualTotalLoss 61 false = true := by decide

/-- 未满六十日的，不视为实际全损。 -/
theorem missing_before_sixty_not_deemed :
    missingVesselDeemedActualTotalLoss 59 false = false := by decide

/-- 合同另有约定时，不适用六十日视为实际全损的规则。 -/
theorem missing_contract_override :
    missingVesselDeemedActualTotalLoss 60 true = false := by decide

/-! ## 十一、第二百七十五、二百七十六条：委付 --/

/-- 第 275 条保险人收到委付后的回应：接受、不接受、或者未在合理时间内通知而视为不接受。 -/
@[legal_auxiliary "第二百七十五条委付回应的枚举载体，本身不作出法律判断"]
inductive AbandonmentResponse where
  | accepted
  | declined
  | deemedDeclined
  deriving DecidableEq, Repr

/-- 第 275 条第二款：保险人在合理时间内通知是否接受；未及时通知的视为不接受。 -/
@[legal_model]
def abandonmentResponse (insurerAccepts notifiedInTime : Bool) : AbandonmentResponse :=
  if !notifiedInTime then .deemedDeclined
  else if insurerAccepts then .accepted
  else .declined

/-- 第 275 条第一款：推定全损且被保险人要求按全部损失赔偿时，触发委付义务。 -/
@[legal_model]
def abandonmentDutyTriggered (constructiveTotalLoss claimsTotalLoss : Bool) : Bool :=
  constructiveTotalLoss && claimsTotalLoss

/-- 第 275 条第一款、第二款：有效委付须推定全损且要求全损赔偿、在合理时间内、不得附带
    任何条件。 -/
@[legal_model]
def abandonmentClaimValid (constructiveTotalLoss claimsTotalLoss reasonableTime
    unconditional : Bool) : Bool :=
  constructiveTotalLoss && claimsTotalLoss && reasonableTime && unconditional

/-- 第 275 条第三款：委付一经保险人接受不得撤回；未被接受的委付不存在撤回已生效委付的
    问题。 -/
@[legal_model]
def abandonmentWithdrawable : AbandonmentResponse → Bool
  | .accepted => false
  | .declined => true
  | .deemedDeclined => true

/-- 保险人接受且及时通知的为接受；同意但未及时通知的视为不接受；明确不接受的为不接受。 -/
theorem abandonment_response_rule :
    abandonmentResponse true true = .accepted ∧
      abandonmentResponse true false = .deemedDeclined ∧
      abandonmentResponse false true = .declined := by decide

/-- 推定全损且要求按全部损失赔偿时，被保险人应当委付保险标的。 -/
theorem constructive_total_loss_full_claim_triggers_abandonment :
    abandonmentDutyTriggered true true = true ∧ abandonmentDutyTriggered true false = false := by
  decide

/-- 委付不得附带任何条件：附条件的委付无效，无条件且满足其余要件时有效。 -/
theorem conditional_abandonment_invalid :
    abandonmentClaimValid true true true false = false ∧
      abandonmentClaimValid true true true true = true := by decide

/-- 保险人接受的委付不得撤回。 -/
theorem accepted_abandonment_irrevocable :
    abandonmentWithdrawable .accepted = false := rfl

/-- 保险人接受委付与否的后果。 -/
@[legal_auxiliary "第二百七十六条委付后果的枚举载体，本身不作出法律判断"]
inductive AbandonmentEffect where
  | rightsAndDutiesTransferred
  | noTransfer
  deriving DecidableEq, Repr

/-- 第 276 条：保险人接受委付的，被保险人对委付财产的全部权利和义务转移给保险人；未接受
    的不发生该转移。 -/
@[legal_model]
def abandonmentEffect (accepted : Bool) : AbandonmentEffect :=
  if accepted then .rightsAndDutiesTransferred else .noTransfer

/-- 接受委付后，委付财产上的全部权利和义务转移给保险人。 -/
theorem accepted_abandonment_transfers_all_rights_and_duties :
    abandonmentEffect true = .rightsAndDutiesTransferred := by decide

/-! ## 十二、第二百七十七、二百七十八条：证明资料与代位 --/

/-- 第 277 条：支付保险赔偿前，保险人可以要求被保险人提供与事故性质和损失程度有关的
    证明和资料。 -/
@[legal_model]
def insurerMayRequireClaimProof (paymentMade : Bool) : Bool := !paymentMade

/-- 支付赔偿前本条的要求权成立。 -/
theorem proof_may_be_required_before_payment :
    insurerMayRequireClaimProof false = true := by decide

/-- 第 278 条第一款：第三人造成的责任范围内损失，被保险人向第三人要求赔偿的权利自保险人
    支付赔偿之日起相应转移给保险人（代位）。 -/
@[legal_model]
def subrogationTriggered (thirdPartyCaused insurerPaid : Bool) : Bool :=
  thirdPartyCaused && insurerPaid

/-- 代位的范围：以保险人已支付的赔偿额为限的第三人赔偿请求权。 -/
@[legal_model]
def subrogatedClaimAmount (claimAgainstThirdParty indemnityPaid : Nat) : Nat :=
  min claimAgainstThirdParty indemnityPaid

/-- 第 278 条第二款：被保险人应当提供必要文件和情况并尽力协助保险人追偿。 -/
@[legal_model]
def insuredSubrogationAssistanceDuty (thirdPartyCaused insurerPaid : Bool) : Bool :=
  subrogationTriggered thirdPartyCaused insurerPaid

/-- 转移对象的枚举载体：委付转移标的物上的权利义务，代位转移对第三人的赔偿请求权。 -/
@[legal_auxiliary "区分委付与代位转移对象的枚举载体，本身不作出法律判断"]
inductive TransferObject where
  | subjectMatterRightsAndDuties
  | thirdPartyClaimRight
  | none
  deriving DecidableEq, Repr

/-- 委付转移的对象：成立委付时为委付财产上的权利义务，否则无转移。 -/
@[legal_model]
def abandonmentTransferObject (accepted : Bool) : TransferObject :=
  if accepted then .subjectMatterRightsAndDuties else .none

/-- 代位转移的对象：第三人造成且保险人已赔付时为对第三人的赔偿请求权，否则无转移。 -/
@[legal_model]
def subrogationTransferObject (thirdPartyCaused insurerPaid : Bool) : TransferObject :=
  if subrogationTriggered thirdPartyCaused insurerPaid then .thirdPartyClaimRight else .none

/-- 代位自保险人支付赔偿之日起发生；仅第三人造成但尚未支付时不发生。 -/
theorem subrogation_starts_on_payment :
    subrogationTriggered true true = true ∧ subrogationTriggered true false = false := by decide

/-- **代位范围以赔付金额为限**：保险人从第三人处取得的赔偿请求权不超过其已支付的保险赔偿。 -/
theorem subrogated_claim_limited_to_indemnity_paid (claim indemnityPaid : Nat) :
    subrogatedClaimAmount claim indemnityPaid ≤ indemnityPaid :=
  Nat.min_le_right claim indemnityPaid

/-- 两者转移的对象不同：委付不转移对第三人的赔偿请求权本身，代位不转移标的物上的权利
    义务。 -/
theorem abandonment_and_subrogation_transfer_different_objects :
    abandonmentTransferObject true ≠ subrogationTransferObject true true := by decide

/-! ## 十三、第二百七十九、二百八十条：扣减、抵扣与超额退还 --/

/-- 第 279 条：被保险人未经保险人同意放弃对第三人的权利，或者因过错致使保险人不能行使
    追偿权的，保险人可以相应扣减保险赔偿。 -/
@[legal_model]
def insurerMayReduceForWaiverOrFault (waivedWithoutConsent faultPreventedRecovery : Bool) : Bool :=
  waivedWithoutConsent || faultPreventedRecovery

/-- 相应扣减后的应付赔偿额：扣减额以赔偿额为限，不出现负值。 -/
@[legal_model]
def reducedIndemnity (indemnity deduction : Nat) : Nat :=
  indemnity - min indemnity deduction

/-- 放弃权利或者过错致不能追偿，任一情形即触发扣减；两种情形均无则不触发。 -/
theorem waiver_or_fault_triggers_reduction :
    insurerMayReduceForWaiverOrFault true false = true ∧
      insurerMayReduceForWaiverOrFault false true = true ∧
      insurerMayReduceForWaiverOrFault false false = false := by decide

/-- 相应扣减后的赔偿额不超过原赔偿额。 -/
theorem reduced_indemnity_le (indemnity deduction : Nat) :
    reducedIndemnity indemnity deduction ≤ indemnity := Nat.sub_le _ _

/-- 第 280 条第一款：保险人可以从应付赔偿额中相应扣减被保险人已经从第三人取得的赔偿。 -/
@[legal_model]
def payableAfterThirdPartyRecovery (indemnity thirdPartyRecovery : Nat) : Nat :=
  indemnity - min indemnity thirdPartyRecovery

/-- 第 280 条第二款：保险人从第三人取得的赔偿超过其支付的保险赔偿的，超过部分应退还
    被保险人。 -/
@[legal_model]
def refundFromInsurer (recovery indemnityPaid : Nat) : Nat :=
  recovery - min recovery indemnityPaid

/-- **避免双重受偿**：第三人的赔偿与保险人的应付赔偿之和恰为原赔偿额（被保险人已从第三人
    取得的赔偿在应付额中相应扣减）。 -/
theorem third_party_offset_prevents_double_recovery (indemnity thirdPartyRecovery : Nat) :
    payableAfterThirdPartyRecovery indemnity thirdPartyRecovery +
        min indemnity thirdPartyRecovery = indemnity := by
  unfold payableAfterThirdPartyRecovery
  exact Nat.sub_add_cancel (Nat.min_le_left indemnity thirdPartyRecovery)

/-- 保险人从第三人处取得的赔偿超过其支付的保险赔偿时，存在应退还的超过部分。 -/
theorem excess_recovery_refunded (recovery indemnityPaid : Nat) (h : indemnityPaid < recovery) :
    0 < refundFromInsurer recovery indemnityPaid := by
  unfold refundFromInsurer
  rw [Nat.min_eq_right (Nat.le_of_lt h)]
  omega

/-! ## 十四、第二百八十一、二百八十二条：放弃权利与全损后的权利取得 --/

/-- 第 281 条第一款：保险人可以放弃对保险标的的权利、全额支付合同约定的保险赔偿，以解除
    对保险标的的义务。 -/
@[legal_model]
def insurerMayAbandonSubjectRightsToDischarge (waivesRights paysFullAgreedIndemnity : Bool) :
    Bool :=
  waivesRights && paysFullAgreedIndemnity

/-- 第 281 条第二款前半：保险人行使该权利，应当自收到赔偿损失通知之日起七日内通知被保险
    人。`daysAfterReceipt` 为收到通知后经过的天数。 -/
@[legal_model]
def abandonmentNoticeWithinSevenDays (daysAfterReceipt : Nat) : Bool :=
  decide (daysAfterReceipt ≤ 7)

/-- 第 281 条第二款后半：被保险人收到通知前为避免或者减少损失支付的必要的合理费用，由
    保险人偿还。 -/
@[legal_model]
def preNoticeMitigationCostsRepayable (paidBeforeNotice : Bool) (costs : Nat) : Nat :=
  if paidBeforeNotice then costs else 0

/-- 放弃权利与全额支付约定赔偿两者俱备，方为第 281 条的解除义务方式。 -/
theorem insurer_abandon_rights_with_full_payment :
    insurerMayAbandonSubjectRightsToDischarge true true = true ∧
      insurerMayAbandonSubjectRightsToDischarge true false = false ∧
      insurerMayAbandonSubjectRightsToDischarge false true = false := by decide

/-- 七日通知期限的边界：第七日仍在期限内，第八日逾期。 -/
theorem seven_day_notice_boundary :
    abandonmentNoticeWithinSevenDays 7 = true ∧
      abandonmentNoticeWithinSevenDays 8 = false := by decide

/-- 通知前支付的合理费用由保险人偿还；通知后支付的不属于本款偿还范围。 -/
theorem pre_notice_costs_repaid (costs : Nat) :
    preNoticeMitigationCostsRepayable true costs = costs ∧
      preNoticeMitigationCostsRepayable false costs = 0 := by
  simp [preNoticeMitigationCostsRepayable]

/-- 第 282 条：除第 281 条情形外，保险标的发生全损、保险人支付全部保险金额的，取得对保险
    标的的全部权利。 -/
@[legal_model]
def insurerAcquiresAllSubjectRights (article281Exercised fullLossPaidFullSumInsured : Bool)
    (sumInsured insurableValue : Nat) : Bool :=
  !article281Exercised && fullLossPaidFullSumInsured && decide (insurableValue ≤ sumInsured)

/-- 第 282 条但书：不足额保险时，保险人按照保险金额与保险价值的比例取得部分权利。 -/
@[legal_model]
def insurerAcquiresPartialSubjectRights (article281Exercised fullLossPaidFullSumInsured : Bool)
    (sumInsured insurableValue : Nat) : Bool :=
  !article281Exercised && fullLossPaidFullSumInsured && decide (sumInsured < insurableValue)

/-- 第 282 条的比例：保险人取得对保险标的权利的比例份额，以百分比近似记录为
    `保险金额 * 100 / 保险价值`。 -/
@[legal_model]
def insurerSubjectRightShare (sumInsured insurableValue : Nat) : Nat :=
  if insurableValue = 0 then 0 else sumInsured * 100 / insurableValue

/-- 足额保险、全损并支付全部保险金额且未行使第 281 条权利时，保险人取得全部权利，不适用
    部分权利规则。 -/
theorem full_insurance_total_loss_acquires_all_rights :
    insurerAcquiresAllSubjectRights false true 100 100 = true ∧
      insurerAcquiresPartialSubjectRights false true 100 100 = false := by decide

/-- 不足额保险、全损并支付全部保险金额时，保险人按比例取得部分权利。 -/
theorem under_insurance_acquires_partial_rights :
    insurerAcquiresAllSubjectRights false true 80 100 = false ∧
      insurerAcquiresPartialSubjectRights false true 80 100 = true := by decide

/-- 第 282 条「除本法第二百八十一条规定外」：保险人行使第 281 条放弃权利并全额赔付的，
    不发生第 282 条的权利取得。 -/
theorem article281_precludes_282_acquisition :
    insurerAcquiresAllSubjectRights true true 80 100 = false ∧
      insurerAcquiresPartialSubjectRights true true 80 100 = false := by decide

/-- 不足额保险时保险人取得权利的比例份额小于 100%，即只能取得部分权利。 -/
theorem under_insurance_right_share_less_than_full (sumInsured insurableValue : Nat)
    (h : sumInsured < insurableValue) (hv : 0 < insurableValue) :
    insurerSubjectRightShare sumInsured insurableValue < 100 := by
  unfold insurerSubjectRightShare
  have hne : insurableValue ≠ 0 := Nat.ne_of_gt hv
  simp [hne]
  rw [Nat.div_lt_iff_lt_mul hv]
  have hmul : sumInsured * 100 < insurableValue * 100 :=
    Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 100)
  simpa [Nat.mul_comm] using hmul

/-! ## 十五、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百六十三条原文：发生海上保险事故造成损失后，保险人应当及时向被保险人支付保险赔偿。 -/
@[legal_source] def statuteText263 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 263, "0"⟩
  quotation := "发生海上保险事故造成损失后，保险人应当及时向被保险人支付保险赔偿。"

/-- 第二百六十四条原文：赔偿以保险金额为限，不足额保险的部分损失按保险金额与保险价值的比例承担。 -/
@[legal_source] def statuteText264 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 264, "0"⟩
  quotation := "保险人赔偿海上保险事故造成的损失，以保险金额为限。保险金额低于保险价值的，在保险标的发生部分损失时，保险人按照保险金额与保险价值的比例承担赔偿责任。"

/-- 第二百六十五条原文：多次海上保险事故损失总和超过保险金额仍应赔偿；部分损失后未经修复又发生全部损失的按全部损失赔偿。 -/
@[legal_source] def statuteText265 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 265, "0"⟩
  quotation := "保险标的在保险期间发生几次海上保险事故所造成的损失，即使损失金额的总和超过保险金额，保险人也应当赔偿。但是，对发生部分损失后未经修复又发生全部损失的，保险人按照全部损失赔偿。"

/-- 第二百六十六条原文：施救、检验、估价与执行特别通知的费用另行支付，以相当于保险金额的数额为限，不足额时按比例。 -/
@[legal_source] def statuteText266 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 266, "0"⟩
  quotation := "被保险人为防止或者减少根据合同可以得到赔偿的损失而支出的必要的合理费用，为确定海上保险事故的性质、程度而支出的检验、估价等合理费用，以及为执行保险人的特别通知而支出的费用，应当由保险人在保险标的损失赔偿之外另行支付。\n保险人对前款规定的费用的支付，以相当于保险金额的数额为限。\n保险金额低于保险价值的，除合同另有约定外，保险人应当按照保险金额与保险价值的比例，支付本条规定的费用。"

/-- 第二百六十七条原文：保险金额低于共同海损分摊价值的按比例赔偿共同海损分摊。 -/
@[legal_source] def statuteText267 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 267, "0"⟩
  quotation := "保险金额低于共同海损分摊价值的，保险人按照保险金额同分摊价值的比例赔偿共同海损分摊。"

/-- 第二百六十八条原文：被保险人故意造成的损失，保险人不承担赔偿责任。 -/
@[legal_source] def statuteText268 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 268, "0"⟩
  quotation := "对于被保险人故意造成的损失，保险人不承担赔偿责任。"

/-- 第二百六十九条原文：货物损失的法定除外原因（迟延、行市变化、自然损耗与本身缺陷、自然特性、包装不当）。 -/
@[legal_source] def statuteText269 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 269, "0"⟩
  quotation := "除合同另有约定外，因下列原因之一造成货物损失的，保险人不承担赔偿责任：\n（一）航行迟延、交货迟延或者行市变化；\n（二）货物的自然损耗、本身的缺陷和自然特性；\n（三）包装不当。"

/-- 第二百七十条原文：船舶损失的法定除外原因（不适航、自然磨损或者锈蚀）及运费保险的适用。 -/
@[legal_source] def statuteText270 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 270, "0"⟩
  quotation := "除合同另有约定外，因下列原因之一造成保险船舶损失的，保险人不承担赔偿责任：\n（一）船舶开航时不适航，但是在船舶定期保险中被保险人不知道且不应当知道的除外；\n（二）船舶自然磨损或者锈蚀。\n运费保险适用前款规定。"

/-- 第二百七十一条原文：实际全损的三种情形（灭失、完全失去原有形体效用、不能再归被保险人拥有）。 -/
@[legal_source] def statuteText271 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 271, "0"⟩
  quotation := "保险标的发生海上保险事故后灭失，或者受到严重损坏完全失去原有形体、效用，或者不能再归被保险人所拥有的，为实际全损。"

/-- 第二百七十二条原文与版本定位（主法源：推定全损的临界判据）。引文逐字取自
    `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 272, "0"⟩
  quotation := "船舶发生海上保险事故后，认为实际全损已经不可避免，或者为避免发生实际全损所需支付的费用超过保险价值的，为推定全损。\n货物发生海上保险事故后，认为实际全损已经不可避免，或者为避免发生实际全损所需支付的费用与继续将货物运抵目的地的费用之和超过保险价值的，为推定全损。"

/-- 第二百七十三条原文：部分损失的定义（不属于实际全损和推定全损的损失）。 -/
@[legal_source] def statuteText273 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 273, "0"⟩
  quotation := "不属于实际全损和推定全损的损失，为部分损失。"

/-- 第二百七十四条原文：船舶失踪满六十日视为实际全损。 -/
@[legal_source] def statuteText274 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 274, "0"⟩
  quotation := "船舶在合理时间内未从被获知最后消息的地点抵达目的地，除合同另有约定外，满六十日后仍没有获知其消息的，为船舶失踪。船舶失踪视为实际全损。"

/-- 第二百七十五条原文：推定全损时的委付、保险人的接受或者不接受、视为不接受、不得附条件和不得撤回。 -/
@[legal_source] def statuteText275 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 275, "0"⟩
  quotation := "保险标的发生推定全损，被保险人要求保险人按照全部损失赔偿的，应当在合理的时间内向保险人委付保险标的。保险人可以接受委付，也可以不接受委付，但是应当在合理的时间内将接受委付或者不接受委付的决定通知被保险人。保险人未在合理的时间内通知被保险人是否接受委付的，视为不接受委付。\n委付不得附带任何条件。委付一经保险人接受，不得撤回。"

/-- 第二百七十六条原文：接受委付后委付财产的全部权利和义务转移给保险人。 -/
@[legal_source] def statuteText276 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 276, "0"⟩
  quotation := "保险人接受委付的，被保险人对委付财产的全部权利和义务转移给保险人。"

/-- 第二百七十七条原文：支付赔偿前保险人可以要求被保险人提供证明和资料。 -/
@[legal_source] def statuteText277 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 277, "0"⟩
  quotation := "海上保险事故发生后，保险人向被保险人支付保险赔偿前，可以要求被保险人提供与确认海上保险事故性质和损失程度有关的证明和资料。"

/-- 第二百七十八条原文：代位求偿自赔付之日起相应转移，被保险人的协助义务。 -/
@[legal_source] def statuteText278 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 278, "0"⟩
  quotation := "保险标的发生保险责任范围内的损失是由第三人造成的，被保险人向第三人要求赔偿的权利，自保险人支付赔偿之日起，相应转移给保险人。\n被保险人应当向保险人提供必要的文件和其所需要知道的情况，并尽力协助保险人向第三人追偿。"

/-- 第二百七十九条原文：被保险人放弃权利或者过错致不能追偿的，保险人可以相应扣减赔偿。 -/
@[legal_source] def statuteText279 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 279, "0"⟩
  quotation := "被保险人未经保险人同意放弃向第三人要求赔偿的权利，或者因过错致使保险人不能行使追偿权利的，保险人可以相应扣减保险赔偿。"

/-- 第二百八十条原文：被保险人已从第三人取得赔偿的扣减，保险人超额取得赔偿的退还。 -/
@[legal_source] def statuteText280 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 280, "0"⟩
  quotation := "保险人支付保险赔偿时，可以从应支付的赔偿额中相应扣减被保险人已经从第三人取得的赔偿。\n保险人从第三人取得的赔偿，超过其支付的保险赔偿的，超过部分应当退还给被保险人。"

/-- 第二百八十一条原文：保险人放弃标的权利、全额支付以解除义务，七日内通知，通知前费用偿还。 -/
@[legal_source] def statuteText281 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 281, "0"⟩
  quotation := "发生海上保险事故后，保险人有权放弃对保险标的的权利，全额支付合同约定的保险赔偿，以解除对保险标的的义务。\n保险人行使前款规定的权利，应当自收到被保险人有关赔偿损失的通知之日起的七日内通知被保险人；被保险人收到通知前为避免或者减少损失而支付的必要的合理费用，由保险人偿还。"

/-- 第二百八十二条原文：全损支付全部保险金额取得全部权利，不足额保险按比例取得部分权利。 -/
@[legal_source] def statuteText282 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 282, "0"⟩
  quotation := "除本法第二百八十一条规定外，保险标的发生全损，保险人支付全部保险金额的，取得对保险标的的全部权利；但是，在不足额保险的情况下，保险人按照保险金额与保险价值的比例取得对保险标的的部分权利。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, insurerPromptPaymentDuty, partialLossPayable,
   totalLossPayable, lossIndemnity, perAccidentPayable, aggregateAccidentPayable,
   successiveAccidentPayable, sueAndLabourPayable, totalRecoveryWithExpenses,
   generalAveragePayable, insurerLiableForIntentionalLoss, cargoExcludedByStatute,
   insurerLiableForCargoLoss, unseaworthinessExcluded, shipExcludedByStatute,
   insurerLiableForShipLoss, insurerLiableForFreightLoss, isActualTotalLoss,
   shipConstructiveTotalLoss, cargoConstructiveTotalLoss, isPartialLoss, classifyLoss,
   missingVesselDeemedActualTotalLoss, abandonmentResponse, abandonmentDutyTriggered,
   abandonmentClaimValid, abandonmentWithdrawable, abandonmentEffect, insurerMayRequireClaimProof,
   subrogationTriggered, subrogatedClaimAmount, insuredSubrogationAssistanceDuty,
   abandonmentTransferObject, subrogationTransferObject, insurerMayReduceForWaiverOrFault,
   reducedIndemnity, payableAfterThirdPartyRecovery, refundFromInsurer,
   insurerMayAbandonSubjectRightsToDischarge, abandonmentNoticeWithinSevenDays,
   preNoticeMitigationCostsRepayable, insurerAcquiresAllSubjectRights,
   insurerAcquiresPartialSubjectRights, insurerSubjectRightShare)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十三章后半海上保险赔偿与给付（第二百六十三至二百八十二条）：发生海上保险事故造成损失后保险人应及时支付赔偿（263）；赔偿以保险金额为限，不足额保险的部分损失按保险金额与保险价值的比例承担（264）；同一保险期间多次事故损失总和超过保险金额仍应赔偿，但部分损失后未经修复又发生全部损失的按全部损失赔偿（265）；施救、检验、估价与特别通知费用在损失赔偿之外另行支付，以相当于保险金额的数额为限，不足额时按比例（266）；不足额时共同海损分摊按保险金额与分摊价值的比例赔偿（267）；被保险人故意造成的损失不赔（268）；货物与船舶的法定除外原因及合同另有约定的优先（269、270），运费保险适用船舶保险规则；实际全损为灭失、完全失去原有形体效用或者不能再归被保险人拥有（271）；船舶与货物的推定全损以实际全损不可避免或者所需费用超过保险价值为判据，临界点严格大于（272）；部分损失为不属于实际全损和推定全损的损失（273）；船舶失踪满六十日视为实际全损（274）；推定全损要求全损赔偿的应委付，委付不得附条件，保险人未在合理时间内通知视为不接受，接受后不得撤回（275）；接受委付后委付财产的全部权利义务转移给保险人（276）；赔付前保险人可要求证明资料（277）；第三人造成的损失代位求偿自赔付之日起相应转移并以赔付额为限，被保险人负协助义务（278）；放弃权利或者过错致不能追偿的相应扣减（279）；扣减被保险人已从第三人取得的赔偿，保险人超额取得的应退还被保险人（280）；保险人可放弃标的权利并全额支付以解除义务，七日内通知，通知前的合理费用由保险人偿还（281）；除281条外全损并支付全部保险金额的保险人取得全部权利，不足额保险按比例取得部分权利（282）"
      scopeNote := "覆盖第二百六十三至二百八十二条共 20 条。金额、保险价值与费用以分为单位的 Nat 整数记录，比例赔付用 Nat 除法表达，不引入舍入；不足额保险的赔偿上限与比例结构衔接第二百四十四条 effectiveInsuredAmount。费用、修复费用、扣减额、赔偿额等数值作为输入参数，是否故意、是否适航、是否知道或者应当知道、是否在合理时间内通知、是否合同另有约定等属外部认定的事实，以 Bool 输入承载。第 265 条多次事故的每次赔付以有效保险金额为限，未在每次事故上重复展开第 264 条的不足额比例；第 266 条费用是否「必要且合理」、第 281 条费用是否「必要且合理」作为外部事实输入。"
      supporting :=
        [⟨statuteText263, .relatedProvision, "第二百六十三条提供保险事故后的及时支付义务"⟩,
         ⟨statuteText264, .relatedProvision, "第二百六十四条提供保险金额上限与不足额比例赔偿"⟩,
         ⟨statuteText265, .relatedProvision, "第二百六十五条提供多次事故的累积赔偿与全损例外"⟩,
         ⟨statuteText266, .relatedProvision, "第二百六十六条提供施救、检验、估价与特别通知费用的另行支付"⟩,
         ⟨statuteText267, .relatedProvision, "第二百六十七条提供共同海损分摊的不足额比例"⟩,
         ⟨statuteText268, .relatedProvision, "第二百六十八条提供故意造成损失的免责"⟩,
         ⟨statuteText269, .relatedProvision, "第二百六十九条提供货物损失的法定除外原因"⟩,
         ⟨statuteText270, .relatedProvision, "第二百七十条提供船舶损失的除外原因与运费保险适用"⟩,
         ⟨statuteText271, .relatedProvision, "第二百七十一条提供实际全损的三种情形"⟩,
         ⟨statuteText273, .relatedProvision, "第二百七十三条提供部分损失的定义"⟩,
         ⟨statuteText274, .relatedProvision, "第二百七十四条提供船舶失踪视为实际全损"⟩,
         ⟨statuteText275, .relatedProvision, "第二百七十五条提供委付的通知、条件与撤回规则"⟩,
         ⟨statuteText276, .relatedProvision, "第二百七十六条提供委付接受后的权利义务转移"⟩,
         ⟨statuteText277, .relatedProvision, "第二百七十七条提供支付前要求证明资料的权利"⟩,
         ⟨statuteText278, .relatedProvision, "第二百七十八条提供代位求偿的时点、范围与协助义务"⟩,
         ⟨statuteText279, .relatedProvision, "第二百七十九条提供放弃权利或者过错致不能追偿的扣减"⟩,
         ⟨statuteText280, .relatedProvision, "第二百八十条提供第三人赔偿的抵扣与超额退还"⟩,
         ⟨statuteText281, .relatedProvision, "第二百八十一条提供保险人放弃标的权利、七日通知与费用偿还"⟩,
         ⟨statuteText282, .relatedProvision, "第二百八十二条提供全损后的权利取得与不足额比例"⟩]
      assumptions := ["金额、保险价值、费用与赔偿额以「分」为单位的 Nat 整数记录，比例赔付用 Nat 除法表达，不设舍入",
        "第 262 条已要求被保险人采取必要合理措施防止或者减少损失；第 266 条的费用支付范围只建于本条列举的三类费用与合同约定的保额上限，不展开费用合理性的实质认定",
        "第 272 条推定全损的临界判据用严格不等式：费用恰好等于保险价值且实际全损并非不可避免时不构成推定全损",
        "第 265 条 «部分损失后未经修复又发生全部损失» 以 priorPartialUnrepaired 与 newIsTotalLoss 两个布尔输入承载，按全文赔偿不再叠加先前部分损失",
        "第 282 条不足额保险取得部分权利以比例份额 insurerSubjectRightShare 承载，用百分比近似表达，仅示比例关系而非精确分配算法",
        "第 275 条委付要在合理时间内向保险人作出；第 278 条代位以第三方致损和保险人赔付两项事实为触发，不以第三方是否已经赔偿为前提"]
      externalFacts := ["损失是否属于保险责任范围、是实际全损、推定全损还是部分损失，损失金额与受损价值如何认定",
        "保险金额与保险价值的数额，是否属于不足额保险，是否属于超额保险",
        "同一保单期间内发生几次事故、每次事故损失额、部分损失是否已修复、新发事故是否为全部损失",
        "费用是否为防止或者减少可以赔偿的损失而支出的必要合理费用，检验、估价费用是否合理，是否为执行保险人的特别通知而支出",
        "共同海损分摊价值与分摊额",
        "被保险人是否故意造成损失",
        "货物损失是否由航行迟延、交货迟延、行市变化、自然损耗、本身缺陷、自然特性、包装不当引起，合同是否另有约定",
        "船舶开航时是否适航，是否为定期保险，被保险人是否知道且不应当知道不适航，是否存在自然磨损或者锈蚀，运费保险是否适用",
        "实际全损是否已经不可避免，避免实际全损所需费用、继续将货物运抵目的地的费用与保险价值是否超过",
        "船舶是否在合理时间内未抵达目的地、满六十日仍无消息，合同是否另有约定",
        "是否发生推定全损、被保险人是否要求按全部损失赔偿、是否在合理时间内委付、是否附带条件、保险人是否在合理时间内接受或者通知",
        "第三人是否造成责任范围内的损失、保险人是否支付赔偿、代位求偿的赔偿范围与赔付额、被保险人是否提供文件并协助追偿",
        "被保险人是否未经保险人同意放弃对第三人的权利、是否因过错致使保险人不能行使追偿权、扣减额",
        "被保险人是否已经从第三人取得赔偿、保险人是否已经从第三人取得赔偿、各自数额",
        "保险人是否放弃对保险标的的权利、是否全额支付合同约定的赔偿、收到赔偿损失通知后的天数、通知前是否支付必要合理费用",
        "是否属于第 281 条情形、全损时是否支付全部保险金额、保险金额是否低于保险价值"]
      }
    MaritimeInsuranceIndemnity.moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity
