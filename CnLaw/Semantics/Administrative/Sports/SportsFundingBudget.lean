import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十七条：体育事业经费预算与投入机制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十七条：

县级以上人民政府应当将体育事业经费列入本级预算，建立与国民经济和社会发展相适应的投入机制。

本模块核验第77条：县级以上人民政府将体育事业经费列入本级预算 ∧ 建立与国民经济和社会发展相适应的投入机制 → 第77条要求成立。
预算列入与投入机制的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsFundingBudget

open CnLaw CnLaw.Organization

@[legal_model] structure SportsFundingBudgetFacts where
  /-- 县级以上人民政府将体育事业经费列入本级预算。 -/
  includesSportsFundsInOwnBudget : FactStatus
  /-- 建立与国民经济和社会发展相适应的投入机制。 -/
  establishesInvestmentMechanismAdaptedToDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77SportsFundingBudget :
    LegalModel (SportsFundingBudgetFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 77 "1"
       "县级以上人民政府应当将体育事业经费列入本级预算，建立与国民经济和社会发展相适应的投入机制。"
     methods := [.literal]
     conclusion := "县级以上人民政府将体育事业经费列入本级预算 ∧ 建立与国民经济和社会发展相适应的投入机制的，第77条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第77条两要件：预算列入与投入机制的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上人民政府将体育事业经费列入本级预算，是否建立与国民经济和社会发展相适应的投入机制。"] },
   fun f =>
     f.includesSportsFundsInOwnBudget.and
       f.establishesInvestmentMechanismAdaptedToDevelopment⟩

theorem art77_sports_funding_budget_iff (f : SportsFundingBudgetFacts) :
    art77SportsFundingBudget.expected f = .established ↔
      (f.includesSportsFundsInOwnBudget = .established ∧
        f.establishesInvestmentMechanismAdaptedToDevelopment = .established) := by
  unfold art77SportsFundingBudget
  simp only [FactStatus.and_eq_established_iff]

theorem art77_sports_funding_budget_negated_iff (f : SportsFundingBudgetFacts) :
    art77SportsFundingBudget.expected f = .negated ↔
      (f.includesSportsFundsInOwnBudget = .negated ∨
        f.establishesInvestmentMechanismAdaptedToDevelopment = .negated) := by
  unfold art77SportsFundingBudget
  simp only [FactStatus.and_eq_negated_iff]

theorem art77_sports_funding_budget_edges :
    art77SportsFundingBudget.expected ⟨.established, .established⟩ = .established ∧
    art77SportsFundingBudget.expected ⟨.negated, .established⟩ = .negated ∧
    art77SportsFundingBudget.expected ⟨.established, .negated⟩ = .negated ∧
    art77SportsFundingBudget.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art77SportsFundingBudget.reading.source.provision.article.base,
        art77SportsFundingBudget.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(77, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsFundingBudget
