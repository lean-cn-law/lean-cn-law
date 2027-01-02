import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第十一条：家庭教育研究与专业人才培养

现行《中华人民共和国家庭教育促进法》（`cn_06_028`，2021-10-23 通过，2022-01-01 施行）第十一条：

国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。

本模块核验第11条：国家鼓励开展家庭教育研究 ∧ 鼓励高等学校开设家庭教育专业课程 ∧ 支持师范院校和有条件高校加强家庭教育学科建设 ∧ 培养家庭教育服务专业人才 ∧ 开展家庭教育服务人员培训 → 第11条要求成立。
各项鼓励支持与培养培训的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining

open CnLaw CnLaw.Organization

@[legal_model] structure FamilyEducationResearchAndTrainingFacts where
  /-- 国家鼓励开展家庭教育研究。 -/
  stateEncouragesFamilyEducationResearch : FactStatus
  /-- 鼓励高等学校开设家庭教育专业课程。 -/
  encouragesHigherEducationInstitutionsToOfferFamilyEducationCourses : FactStatus
  /-- 支持师范院校和有条件的高等学校加强家庭教育学科建设。 -/
  supportsNormalAndQualifiedHigherEducationInstitutionsInDisciplineConstruction : FactStatus
  /-- 培养家庭教育服务专业人才。 -/
  cultivatesFamilyEducationServiceProfessionals : FactStatus
  /-- 开展家庭教育服务人员培训。 -/
  conductsTrainingForFamilyEducationServicePersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11FamilyEducationResearchAndTraining :
    LegalModel (FamilyEducationResearchAndTrainingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2022-01-01"⟩ 11 "1"
       "国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。"
     methods := [.literal]
     conclusion := "鼓励开展研究 ∧ 鼓励高校开设专业课程 ∧ 支持加强学科建设 ∧ 培养专业人才 ∧ 开展人员培训的，第11条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第11条五要件：研究鼓励、高校课程、学科建设、人才培养与人员培训的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家鼓励开展家庭教育研究，是否鼓励高等学校开设家庭教育专业课程，是否支持师范院校和有条件高校加强家庭教育学科建设，是否培养家庭教育服务专业人才，是否开展家庭教育服务人员培训。"] },
   fun f =>
     ((((f.stateEncouragesFamilyEducationResearch.and
        f.encouragesHigherEducationInstitutionsToOfferFamilyEducationCourses).and
        f.supportsNormalAndQualifiedHigherEducationInstitutionsInDisciplineConstruction).and
        f.cultivatesFamilyEducationServiceProfessionals).and
        f.conductsTrainingForFamilyEducationServicePersonnel)⟩

theorem art11_family_education_research_training_iff (f : FamilyEducationResearchAndTrainingFacts) :
    art11FamilyEducationResearchAndTraining.expected f = .established ↔
      (f.stateEncouragesFamilyEducationResearch = .established ∧
        f.encouragesHigherEducationInstitutionsToOfferFamilyEducationCourses = .established ∧
        f.supportsNormalAndQualifiedHigherEducationInstitutionsInDisciplineConstruction = .established ∧
        f.cultivatesFamilyEducationServiceProfessionals = .established ∧
        f.conductsTrainingForFamilyEducationServicePersonnel = .established) := by
  unfold art11FamilyEducationResearchAndTraining
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_family_education_research_training_negated_iff (f : FamilyEducationResearchAndTrainingFacts) :
    art11FamilyEducationResearchAndTraining.expected f = .negated ↔
      (f.stateEncouragesFamilyEducationResearch = .negated ∨
        f.encouragesHigherEducationInstitutionsToOfferFamilyEducationCourses = .negated ∨
        f.supportsNormalAndQualifiedHigherEducationInstitutionsInDisciplineConstruction = .negated ∨
        f.cultivatesFamilyEducationServiceProfessionals = .negated ∨
        f.conductsTrainingForFamilyEducationServicePersonnel = .negated) := by
  unfold art11FamilyEducationResearchAndTraining
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_family_education_research_training_edges :
    art11FamilyEducationResearchAndTraining.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art11FamilyEducationResearchAndTraining.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11FamilyEducationResearchAndTraining.reading.source.provision.article.base,
        art11FamilyEducationResearchAndTraining.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining
