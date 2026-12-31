import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十五条：教育帮扶的场所条件与人民团体协助

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十五条：

县级以上地方人民政府及其有关部门应当通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件，组织动员社会力量参与教育帮扶工作。

有关人民团体应当依法协助社区矫正机构做好教育帮扶工作。

本模块核验第35条的两组要件：
政府支持：县级以上地方人民政府及其有关部门通过多种形式提供必要的场所和条件 ∧ 组织动员社会力量参与教育帮扶工作 → 第35条第一款要求成立；
人民团体协助：有关人民团体 ∧ 依法协助社区矫正机构 ∧ 做好教育帮扶工作 → 第35条第二款要求成立。
“县级以上地方人民政府及其有关部门”“多种形式”“必要的场所和条件”“社会力量”“有关人民团体”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EducationSupport

open CnLaw CnLaw.Organization

/-! ## 一、第35条第一款：政府提供场所条件并动员社会力量 -/

@[legal_model] structure GovernmentSupportFacts where
  /-- 县级以上地方人民政府及其有关部门。 -/
  localGovernmentAndDepartments : FactStatus
  /-- 通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件。 -/
  providesNecessaryVenuesAndConditions : FactStatus
  /-- 组织动员社会力量参与教育帮扶工作。 -/
  organizesAndMobilizesSocialForces : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35GovernmentSupport :
    LegalModel (GovernmentSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 35 "1"
       "县级以上地方人民政府及其有关部门应当通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件，组织动员社会力量参与教育帮扶工作。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府及其有关部门 ∧ 通过多种形式提供必要的场所和条件 ∧ 组织动员社会力量参与教育帮扶工作的，第35条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第35条第一款政府支持的三要件：“县级以上地方人民政府及其有关部门”“多种形式”“必要的场所和条件”“社会力量”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府及其有关部门，是否通过多种形式提供必要的场所和条件，是否组织动员社会力量参与教育帮扶工作。"] },
   fun f =>
     (f.localGovernmentAndDepartments.and f.providesNecessaryVenuesAndConditions).and
       f.organizesAndMobilizesSocialForces⟩

theorem art35_government_support_iff (f : GovernmentSupportFacts) :
    art35GovernmentSupport.expected f = .established ↔
      (f.localGovernmentAndDepartments = .established ∧
        f.providesNecessaryVenuesAndConditions = .established ∧
        f.organizesAndMobilizesSocialForces = .established) := by
  unfold art35GovernmentSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art35_government_support_negated_iff (f : GovernmentSupportFacts) :
    art35GovernmentSupport.expected f = .negated ↔
      (f.localGovernmentAndDepartments = .negated ∨
        f.providesNecessaryVenuesAndConditions = .negated ∨
        f.organizesAndMobilizesSocialForces = .negated) := by
  unfold art35GovernmentSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art35_government_support_edges :
    art35GovernmentSupport.expected ⟨.established, .established, .established⟩ = .established ∧
    art35GovernmentSupport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art35GovernmentSupport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art35GovernmentSupport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art35GovernmentSupport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第35条第二款：有关人民团体依法协助 -/

@[legal_model] structure PeopleOrganizationsAssistanceFacts where
  /-- 有关人民团体。 -/
  isRelevantPeopleOrganization : FactStatus
  /-- 依法协助社区矫正机构。 -/
  assistsCommunityCorrectionInstitutionAccordingToLaw : FactStatus
  /-- 做好教育帮扶工作。 -/
  doesEducationAndAssistanceWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35PeopleOrganizationsAssistance :
    LegalModel (PeopleOrganizationsAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 35 "2"
       "有关人民团体应当依法协助社区矫正机构做好教育帮扶工作。"
     methods := [.literal]
     conclusion := "有关人民团体 ∧ 依法协助社区矫正机构 ∧ 做好教育帮扶工作的，第35条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第35条第二款“有关人民团体应当依法协助社区矫正机构做好教育帮扶工作”的三要件：“有关人民团体”“依法协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关人民团体，是否依法协助社区矫正机构，是否做好教育帮扶工作。"] },
   fun f =>
     (f.isRelevantPeopleOrganization.and
        f.assistsCommunityCorrectionInstitutionAccordingToLaw).and
       f.doesEducationAndAssistanceWork⟩

theorem art35_people_organizations_assistance_iff (f : PeopleOrganizationsAssistanceFacts) :
    art35PeopleOrganizationsAssistance.expected f = .established ↔
      (f.isRelevantPeopleOrganization = .established ∧
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .established ∧
        f.doesEducationAndAssistanceWork = .established) := by
  unfold art35PeopleOrganizationsAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art35_people_organizations_assistance_negated_iff
    (f : PeopleOrganizationsAssistanceFacts) :
    art35PeopleOrganizationsAssistance.expected f = .negated ↔
      (f.isRelevantPeopleOrganization = .negated ∨
        f.assistsCommunityCorrectionInstitutionAccordingToLaw = .negated ∨
        f.doesEducationAndAssistanceWork = .negated) := by
  unfold art35PeopleOrganizationsAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art35_people_organizations_assistance_edges :
    art35PeopleOrganizationsAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art35PeopleOrganizationsAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art35PeopleOrganizationsAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art35PeopleOrganizationsAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art35PeopleOrganizationsAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35GovernmentSupport.reading.source.provision.article.base,
        art35GovernmentSupport.reading.source.provision.paragraph),
      (art35PeopleOrganizationsAssistance.reading.source.provision.article.base,
        art35PeopleOrganizationsAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(35, "1"), (35, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.EducationSupport
