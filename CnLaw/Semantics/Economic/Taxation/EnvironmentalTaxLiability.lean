import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十三条：违反本法的法律责任

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十三条：

纳税人和税务机关、生态环境主管部门及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》、《中华人民共和国环境保护法》和有关法律法规的规定追究法律责任。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第23条：纳税人、税务机关、生态环境主管部门及其工作人员违反本法规定的，依照《税收征收管理法》《环境保护法》和有关法律法规的规定追究法律责任。
本模块不认定立法缺陷；违反本法与否及法律责任的具体承担，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability

open CnLaw CnLaw.Organization

@[legal_model] structure Art23Facts where
  /-- 纳税人、税务机关、生态环境主管部门及其工作人员违反本法规定。 -/
  taxpayersTaxAuthoritiesEcologyEnvironmentDepartmentsAndStaffViolateThisLaw : FactStatus
  /-- 依照《税收征收管理法》、《环境保护法》和有关法律法规的规定追究法律责任。 -/
  legalLiabilityPursuedAccordingToListedAndRelevantLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23 :
    LegalModel (Art23Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 23 "1"
       "纳税人和税务机关、生态环境主管部门及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》、《中华人民共和国环境保护法》和有关法律法规的规定追究法律责任。"
     methods := [.literal]
     conclusion := "纳税人、税务机关、生态环境主管部门及其工作人员违反本法规定的，须依照所列法律和有关法律法规追究法律责任；违反不成立视为未触发。"
     scopeNote := "只核第23条条件性法律责任：违反本法、所列法律法规适用范围及法律责任承担的认定由外部事实或有权解释核定；主体包括纳税人和税务机关、生态环境主管部门及其工作人员。"
     externalFacts := ["纳税人、税务机关、生态环境主管部门及其工作人员是否违反本法规定", "是否依照《税收征收管理法》《环境保护法》和有关法律法规追究法律责任"] },
   fun f =>
     f.taxpayersTaxAuthoritiesEcologyEnvironmentDepartmentsAndStaffViolateThisLaw.not.or
       f.legalLiabilityPursuedAccordingToListedAndRelevantLawsAndRegulations⟩

theorem art23_iff (f : Art23Facts) :
    art23.expected f = .established ↔
      (f.taxpayersTaxAuthoritiesEcologyEnvironmentDepartmentsAndStaffViolateThisLaw = .negated ∨
        f.legalLiabilityPursuedAccordingToListedAndRelevantLawsAndRegulations = .established) := by
  unfold art23
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art23_negated_iff (f : Art23Facts) :
    art23.expected f = .negated ↔
      (f.taxpayersTaxAuthoritiesEcologyEnvironmentDepartmentsAndStaffViolateThisLaw = .established ∧
        f.legalLiabilityPursuedAccordingToListedAndRelevantLawsAndRegulations = .negated) := by
  unfold art23
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art23_edges :
    art23.expected ⟨.negated, .negated⟩ = .established ∧
    art23.expected ⟨.established, .established⟩ = .established ∧
    art23.expected ⟨.established, .negated⟩ = .negated ∧
    art23.expected ⟨.undetermined, .established⟩ = .established ∧
    art23.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art23.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art23.reading.source.provision.article.base,
      art23.reading.source.provision.paragraph) = (23, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability
