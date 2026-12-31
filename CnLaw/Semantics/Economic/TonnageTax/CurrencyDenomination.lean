import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第十九条：吨税税款、滞纳金、罚款以人民币计算

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第十九条：

吨税税款、税款滞纳金、罚款以人民币计算。

本模块核验第19条：吨税税款以人民币计算 ∧ 税款滞纳金以人民币计算 ∧ 罚款以人民币计算 → 第19条要求成立。
计算币种与金额的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination

open CnLaw CnLaw.Organization

@[legal_model] structure CurrencyDenominationFacts where
  /-- 吨税税款以人民币计算。 -/
  tonnageTaxComputedInRMB : FactStatus
  /-- 税款滞纳金以人民币计算。 -/
  latePaymentSurchargeComputedInRMB : FactStatus
  /-- 罚款以人民币计算。 -/
  fineComputedInRMB : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19CurrencyDenomination :
    LegalModel (CurrencyDenominationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_051", "2017-12-27"⟩ 19 "1"
       "吨税税款、税款滞纳金、罚款以人民币计算。"
     methods := [.literal]
     conclusion := "吨税税款、税款滞纳金、罚款均以人民币计算的，第19条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第19条三要件：税款、滞纳金与罚款的计价币种认定由外部事实或有权解释核定。"
     externalFacts := ["吨税税款是否以人民币计算，税款滞纳金是否以人民币计算，罚款是否以人民币计算。"] },
   fun f =>
     (f.tonnageTaxComputedInRMB.and
        f.latePaymentSurchargeComputedInRMB).and
        f.fineComputedInRMB⟩

theorem art19_currency_denomination_iff (f : CurrencyDenominationFacts) :
    art19CurrencyDenomination.expected f = .established ↔
      (f.tonnageTaxComputedInRMB = .established ∧
        f.latePaymentSurchargeComputedInRMB = .established ∧
        f.fineComputedInRMB = .established) := by
  unfold art19CurrencyDenomination
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_currency_denomination_negated_iff (f : CurrencyDenominationFacts) :
    art19CurrencyDenomination.expected f = .negated ↔
      (f.tonnageTaxComputedInRMB = .negated ∨
        f.latePaymentSurchargeComputedInRMB = .negated ∨
        f.fineComputedInRMB = .negated) := by
  unfold art19CurrencyDenomination
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_currency_denomination_edges :
    art19CurrencyDenomination.expected ⟨.established, .established, .established⟩ = .established ∧
    art19CurrencyDenomination.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19CurrencyDenomination.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19CurrencyDenomination.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19CurrencyDenomination.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19CurrencyDenomination.reading.source.provision.article.base,
        art19CurrencyDenomination.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination
