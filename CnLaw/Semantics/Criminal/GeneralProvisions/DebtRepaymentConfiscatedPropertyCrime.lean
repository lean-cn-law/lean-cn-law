import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十条：以没收财产偿还正当债务

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第六十条：

没收财产以前犯罪分子所负的正当债务，需要以没收的财产偿还的，经债权人请求，应当偿还。

本模块核验第60条“应当以没收的财产偿还”的三项要件：没收财产以前犯罪分子所负的正当债务 ∧ 需要以没收的财产偿还 ∧ 经债权人请求。
“正当债务”“没收财产以前”“需要以没收的财产偿还”的认定与原债务的清偿顺位不在本模型；第59条没收财产范围另有模块。

本模块不认定立法缺陷。“正当债务”“没收财产以前”“需要以没收的财产偿还”“债权人请求”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDebtRepaymentConfiscatedProperty

open CnLaw CnLaw.Organization

/-! ## 第60条：以没收财产偿还正当债务的要件 -/

@[legal_model] structure DebtRepaymentConfiscatedPropertyFacts where
  /-- 没收财产以前犯罪分子所负的正当债务。 -/
  legitimateDebtBeforeConfiscation : FactStatus
  /-- 需要以没收的财产偿还。 -/
  needsRepaymentFromConfiscatedProperty : FactStatus
  /-- 经债权人请求。 -/
  creditorRequests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60DebtRepayment :
    LegalModel (DebtRepaymentConfiscatedPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 60 "1"
       "没收财产以前犯罪分子所负的正当债务，需要以没收的财产偿还的，经债权人请求，应当偿还。"
     methods := [.literal]
     conclusion := "没收财产以前犯罪分子所负的正当债务 ∧ 需要以没收的财产偿还 ∧ 经债权人请求的，第60条应当以没收的财产偿还；三要件之一不成立的不成立。"
     scopeNote := "只核第60条应当以没收的财产偿还的三项要件：“正当债务”“没收财产以前”“需要以没收的财产偿还”“债权人请求”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否没收财产以前犯罪分子所负的正当债务，是否需要以没收的财产偿还，是否经债权人请求。"] },
   fun f =>
     (f.legitimateDebtBeforeConfiscation.and
       f.needsRepaymentFromConfiscatedProperty).and f.creditorRequests⟩

theorem art60_debt_repayment_iff (f : DebtRepaymentConfiscatedPropertyFacts) :
    art60DebtRepayment.expected f = .established ↔
      (f.legitimateDebtBeforeConfiscation = .established ∧
        f.needsRepaymentFromConfiscatedProperty = .established ∧
        f.creditorRequests = .established) := by
  unfold art60DebtRepayment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art60_debt_repayment_negated_iff (f : DebtRepaymentConfiscatedPropertyFacts) :
    art60DebtRepayment.expected f = .negated ↔
      (f.legitimateDebtBeforeConfiscation = .negated ∨
        f.needsRepaymentFromConfiscatedProperty = .negated ∨
        f.creditorRequests = .negated) := by
  unfold art60DebtRepayment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art60_debt_repayment_edges :
    art60DebtRepayment.expected ⟨.established, .established, .established⟩ = .established ∧
    art60DebtRepayment.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art60DebtRepayment.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art60DebtRepayment.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art60DebtRepayment.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art60DebtRepayment.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art60DebtRepayment.reading.source.provision.article.base,
        art60DebtRepayment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(60, "1")] := rfl

end CnLaw.Semantics.CriminalDebtRepaymentConfiscatedProperty
