import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十七条：青少年体育培训服务的引导和规范

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十七条：

体育行政部门会同有关部门引导和规范企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。

本模块核验第37条：体育行政部门会同有关部门引导和规范 ∧ 企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务 → 第37条要求成立。
引导和规范及培训服务的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation

open CnLaw CnLaw.Organization

@[legal_model] structure YouthSportsTrainingRegulationFacts where
  /-- 体育行政部门会同有关部门引导和规范。 -/
  sportsDepartmentGuidesAndRegulatesWithRelevantDepartments : FactStatus
  /-- 企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。 -/
  providersOfferYouthSportsTrainingServices : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37YouthSportsTrainingRegulation :
    LegalModel (YouthSportsTrainingRegulationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 37 "1"
       "体育行政部门会同有关部门引导和规范企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。"
     methods := [.literal]
     conclusion := "体育行政部门会同有关部门引导和规范 ∧ 企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务的，第37条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第37条两要件：引导和规范及体育培训服务的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否体育行政部门会同有关部门引导和规范，是否企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。"] },
   fun f =>
     f.sportsDepartmentGuidesAndRegulatesWithRelevantDepartments.and
       f.providersOfferYouthSportsTrainingServices⟩

theorem art37_youth_sports_training_regulation_iff (f : YouthSportsTrainingRegulationFacts) :
    art37YouthSportsTrainingRegulation.expected f = .established ↔
      (f.sportsDepartmentGuidesAndRegulatesWithRelevantDepartments = .established ∧
        f.providersOfferYouthSportsTrainingServices = .established) := by
  unfold art37YouthSportsTrainingRegulation
  simp only [FactStatus.and_eq_established_iff]

theorem art37_youth_sports_training_regulation_negated_iff (f : YouthSportsTrainingRegulationFacts) :
    art37YouthSportsTrainingRegulation.expected f = .negated ↔
      (f.sportsDepartmentGuidesAndRegulatesWithRelevantDepartments = .negated ∨
        f.providersOfferYouthSportsTrainingServices = .negated) := by
  unfold art37YouthSportsTrainingRegulation
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_youth_sports_training_regulation_edges :
    art37YouthSportsTrainingRegulation.expected ⟨.established, .established⟩ = .established ∧
    art37YouthSportsTrainingRegulation.expected ⟨.negated, .established⟩ = .negated ∧
    art37YouthSportsTrainingRegulation.expected ⟨.established, .negated⟩ = .negated ∧
    art37YouthSportsTrainingRegulation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37YouthSportsTrainingRegulation.reading.source.provision.article.base,
        art37YouthSportsTrainingRegulation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(37, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation
