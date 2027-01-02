import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第三十三条：实施细则的制定与批准

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第三十三条：

国务院计量行政部门根据本法制定实施细则，报国务院批准施行。

本模块核验第33条：国务院计量行政部门 ∧ 根据本法制定实施细则 ∧ 报国务院批准施行 → 第33条要求成立。
实施细则制定与批准程序的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.ImplementationRules

open CnLaw CnLaw.Organization

@[legal_model] structure ImplementationRulesFacts where
  /-- 国务院计量行政部门。 -/
  stateCouncilMetrologyDepartment : FactStatus
  /-- 根据本法制定实施细则。 -/
  formulatesImplementationRulesPerThisLaw : FactStatus
  /-- 报国务院批准施行。 -/
  submittedToStateCouncilForApprovalAndImplementation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ImplementationRules :
    LegalModel (ImplementationRulesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 33 "1"
       "国务院计量行政部门根据本法制定实施细则，报国务院批准施行。"
     methods := [.literal]
     conclusion := "国务院计量行政部门 ∧ 根据本法制定实施细则 ∧ 报国务院批准施行的，第33条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第33条三要件：制定主体、依据本法制定与报批程序的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院计量行政部门，是否根据本法制定实施细则，是否报国务院批准施行。"] },
   fun f =>
     (f.stateCouncilMetrologyDepartment.and
        f.formulatesImplementationRulesPerThisLaw).and
        f.submittedToStateCouncilForApprovalAndImplementation⟩

theorem art33_implementation_rules_iff (f : ImplementationRulesFacts) :
    art33ImplementationRules.expected f = .established ↔
      (f.stateCouncilMetrologyDepartment = .established ∧
        f.formulatesImplementationRulesPerThisLaw = .established ∧
        f.submittedToStateCouncilForApprovalAndImplementation = .established) := by
  unfold art33ImplementationRules
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art33_implementation_rules_negated_iff (f : ImplementationRulesFacts) :
    art33ImplementationRules.expected f = .negated ↔
      (f.stateCouncilMetrologyDepartment = .negated ∨
        f.formulatesImplementationRulesPerThisLaw = .negated ∨
        f.submittedToStateCouncilForApprovalAndImplementation = .negated) := by
  unfold art33ImplementationRules
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art33_implementation_rules_edges :
    art33ImplementationRules.expected ⟨.established, .established, .established⟩ = .established ∧
    art33ImplementationRules.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art33ImplementationRules.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art33ImplementationRules.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art33ImplementationRules.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33ImplementationRules.reading.source.provision.article.base,
        art33ImplementationRules.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(33, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.ImplementationRules
