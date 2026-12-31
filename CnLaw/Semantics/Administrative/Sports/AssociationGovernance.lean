import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十七条：单项体育协会的治理与自律

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十七条：

单项体育协会应当接受体育行政部门的指导和监管，健全内部治理机制，制定行业规则，加强行业自律。

本模块核验第67条：单项体育协会接受体育行政部门的指导和监管 ∧ 健全内部治理机制 ∧ 制定行业规则 ∧ 加强行业自律 → 第67条要求成立。
各项治理与自律的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AssociationGovernance

open CnLaw CnLaw.Organization

@[legal_model] structure AssociationGovernanceFacts where
  /-- 接受体育行政部门的指导和监管。 -/
  acceptsGuidanceAndSupervisionOfSportsAdministrativeDepartment : FactStatus
  /-- 健全内部治理机制。 -/
  improvesInternalGovernanceMechanism : FactStatus
  /-- 制定行业规则。 -/
  formulatesIndustryRules : FactStatus
  /-- 加强行业自律。 -/
  strengthensIndustrySelfDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art67AssociationGovernance :
    LegalModel (AssociationGovernanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 67 "1"
       "单项体育协会应当接受体育行政部门的指导和监管，健全内部治理机制，制定行业规则，加强行业自律。"
     methods := [.literal]
     conclusion := "单项体育协会接受体育行政部门指导和监管 ∧ 健全内部治理机制 ∧ 制定行业规则 ∧ 加强行业自律的，第67条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第67条四要件：指导监管、内部治理、行业规则与自律的认定由外部事实或有权解释核定。"
     externalFacts := ["是否接受体育行政部门的指导和监管，是否健全内部治理机制，是否制定行业规则，是否加强行业自律。"] },
   fun f =>
     ((f.acceptsGuidanceAndSupervisionOfSportsAdministrativeDepartment.and
        f.improvesInternalGovernanceMechanism).and
        f.formulatesIndustryRules).and
        f.strengthensIndustrySelfDiscipline⟩

theorem art67_association_governance_iff (f : AssociationGovernanceFacts) :
    art67AssociationGovernance.expected f = .established ↔
      (f.acceptsGuidanceAndSupervisionOfSportsAdministrativeDepartment = .established ∧
        f.improvesInternalGovernanceMechanism = .established ∧
        f.formulatesIndustryRules = .established ∧
        f.strengthensIndustrySelfDiscipline = .established) := by
  unfold art67AssociationGovernance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art67_association_governance_negated_iff (f : AssociationGovernanceFacts) :
    art67AssociationGovernance.expected f = .negated ↔
      (f.acceptsGuidanceAndSupervisionOfSportsAdministrativeDepartment = .negated ∨
        f.improvesInternalGovernanceMechanism = .negated ∨
        f.formulatesIndustryRules = .negated ∨
        f.strengthensIndustrySelfDiscipline = .negated) := by
  unfold art67AssociationGovernance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art67_association_governance_edges :
    art67AssociationGovernance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art67AssociationGovernance.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art67AssociationGovernance.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art67AssociationGovernance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art67AssociationGovernance.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art67AssociationGovernance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art67AssociationGovernance.reading.source.provision.article.base,
        art67AssociationGovernance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(67, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AssociationGovernance
