import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十五条：先予支付与差额支付

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十五条：

保险人自收到赔偿或者给付保险金的请求和有关证明、资料之日起六十日内，对其赔偿或者给付保险金的数额不能确定的，应当根据已有证明和资料可以确定的数额先予支付；保险人最终确定赔偿或者给付保险金的数额后，应当支付相应的差额。

本模块分句核验第25条：
- 前句：自收到请求和有关证明资料之日起六十日内（`daysSinceRequestAndMaterials ≤ 60`）∧ 数额不能确定 ∧ 根据已有证明资料可以确定的数额先予支付 → 第25条前句要求成立。
- 后句：最终确定赔偿或者给付保险金的数额 ∧ 支付相应差额 → 第25条后句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 25, "1"⟩
  quotation := "保险人自收到赔偿或者给付保险金的请求和有关证明、资料之日起六十日内，对其赔偿或者给付保险金的数额不能确定的，应当根据已有证明和资料可以确定的数额先予支付；保险人最终确定赔偿或者给付保险金的数额后，应当支付相应的差额。"

@[legal_model] structure AdvancePaymentFacts where
  /-- 自收到赔偿或者给付保险金的请求和有关证明、资料之日起所经过的天数（自然日，精确整数）。 -/
  daysSinceRequestAndMaterials : Nat
  /-- 对其赔偿或者给付保险金的数额不能确定。 -/
  amountCannotBeDetermined : FactStatus
  /-- 根据已有证明和资料可以确定的数额先予支付。 -/
  advancesPaymentOfDeterminableAmount : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25AdvancePayment :
    LegalModel (AdvancePaymentFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "自收到请求和有关证明资料之日起六十日内（daysSinceRequestAndMaterials ≤ 60）∧ 数额不能确定 ∧ 先予支付可以确定数额的，第25条前句要求成立；否则不成立。"
     scopeNote := "只核第25条前句：收到请求资料之日、数额确定及先予支付的认定由外部事实或有权解释核定；六十日以精确整数天数表达。"
     externalFacts := ["自收到请求和有关证明资料之日起已过几日，赔偿或者给付保险金的数额是否不能确定，是否按可以确定的数额先予支付。"] },
   fun f =>
     ((FactStatus.ofBool (decide (f.daysSinceRequestAndMaterials ≤ 60))).and
        f.amountCannotBeDetermined).and
        f.advancesPaymentOfDeterminableAmount⟩

theorem art25_advance_payment_iff (f : AdvancePaymentFacts) :
    art25AdvancePayment.expected f = .established ↔
      (f.daysSinceRequestAndMaterials ≤ 60 ∧
        f.amountCannotBeDetermined = .established ∧
        f.advancesPaymentOfDeterminableAmount = .established) := by
  unfold art25AdvancePayment
  by_cases h : f.daysSinceRequestAndMaterials ≤ 60 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h] <;>
    grind

theorem art25_advance_payment_negated_iff (f : AdvancePaymentFacts) :
    art25AdvancePayment.expected f = .negated ↔
      (¬ f.daysSinceRequestAndMaterials ≤ 60 ∨
        f.amountCannotBeDetermined = .negated ∨
        f.advancesPaymentOfDeterminableAmount = .negated) := by
  unfold art25AdvancePayment
  by_cases h : f.daysSinceRequestAndMaterials ≤ 60 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h] <;>
    grind

theorem art25_advance_payment_edges :
    art25AdvancePayment.expected ⟨60, .established, .established⟩ = .established ∧
    art25AdvancePayment.expected ⟨61, .established, .established⟩ = .negated ∧
    art25AdvancePayment.expected ⟨1, .negated, .established⟩ = .negated ∧
    art25AdvancePayment.expected ⟨1, .established, .negated⟩ = .negated ∧
    art25AdvancePayment.expected ⟨60, .undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure FinalDifferenceFacts where
  /-- 保险人最终确定赔偿或者给付保险金的数额。 -/
  finalAmountDetermined : FactStatus
  /-- 支付相应的差额。 -/
  paysCorrespondingDifference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25FinalDifference :
    LegalModel (FinalDifferenceFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "最终确定赔偿或者给付保险金的数额 ∧ 支付相应差额的，第25条后句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第25条后句两要件：最终确定数额与支付差额的认定由外部事实或有权解释核定。"
     externalFacts := ["保险人是否最终确定赔偿或者给付保险金的数额，是否支付相应差额。"] },
   fun f => f.finalAmountDetermined.and f.paysCorrespondingDifference⟩

theorem art25_final_difference_iff (f : FinalDifferenceFacts) :
    art25FinalDifference.expected f = .established ↔
      (f.finalAmountDetermined = .established ∧
        f.paysCorrespondingDifference = .established) := by
  unfold art25FinalDifference
  simp only [FactStatus.and_eq_established_iff]

theorem art25_final_difference_negated_iff (f : FinalDifferenceFacts) :
    art25FinalDifference.expected f = .negated ↔
      (f.finalAmountDetermined = .negated ∨
        f.paysCorrespondingDifference = .negated) := by
  unfold art25FinalDifference
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_final_difference_edges :
    art25FinalDifference.expected ⟨.established, .established⟩ = .established ∧
    art25FinalDifference.expected ⟨.negated, .established⟩ = .negated ∧
    art25FinalDifference.expected ⟨.established, .negated⟩ = .negated ∧
    art25FinalDifference.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25AdvancePayment.reading.source.provision.article.base,
        art25AdvancePayment.reading.source.provision.paragraph),
     (art25FinalDifference.reading.source.provision.article.base,
        art25FinalDifference.reading.source.provision.paragraph)] =
      [(25, "1"), (25, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference
