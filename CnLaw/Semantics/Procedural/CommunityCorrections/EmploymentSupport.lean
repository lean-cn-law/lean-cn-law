import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十七条：职业技能培训、就业指导与在校学生学业帮扶

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十七条：

社区矫正机构可以协调有关部门和单位，依法对就业困难的社区矫正对象开展职业技能培训、就业指导，帮助社区矫正对象中的在校学生完成学业。

本模块核验第37条的两组要件：
就业帮扶：协调有关部门和单位 ∧ 就业困难 ∧ 开展职业技能培训 ∧ 就业指导 → 第37条就业帮扶要求成立；
学业帮扶：社区矫正对象中的在校学生 ∧ 帮助完成学业 → 第37条在校学生学业帮扶要求成立。
“协调有关部门和单位”“就业困难”“职业技能培训、就业指导”“在校学生”“完成学业”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EmploymentSupport

open CnLaw CnLaw.Organization

/-! ## 一、第37条：就业困难对象的职业技能培训与就业指导 -/

@[legal_model] structure EmploymentSupportFacts where
  /-- 协调有关部门和单位。 -/
  coordinatesRelevantDepartmentsAndUnits : FactStatus
  /-- 就业困难。 -/
  subjectHasEmploymentDifficulty : FactStatus
  /-- 开展职业技能培训。 -/
  conductsVocationalSkillsTraining : FactStatus
  /-- 就业指导。 -/
  providesEmploymentGuidance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37EmploymentSupport :
    LegalModel (EmploymentSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 37 "1"
       "社区矫正机构可以协调有关部门和单位，依法对就业困难的社区矫正对象开展职业技能培训、就业指导"
     methods := [.literal]
     conclusion := "协调有关部门和单位 ∧ 就业困难 ∧ 开展职业技能培训 ∧ 就业指导的，第37条就业帮扶要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第37条就业帮扶的四要件：“协调有关部门和单位”“就业困难”“职业技能培训、就业指导”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否协调有关部门和单位，是否就业困难，是否开展职业技能培训，是否提供就业指导。"] },
   fun f =>
     ((f.coordinatesRelevantDepartmentsAndUnits.and f.subjectHasEmploymentDifficulty).and
        f.conductsVocationalSkillsTraining).and f.providesEmploymentGuidance⟩

theorem art37_employment_support_iff (f : EmploymentSupportFacts) :
    art37EmploymentSupport.expected f = .established ↔
      (f.coordinatesRelevantDepartmentsAndUnits = .established ∧
        f.subjectHasEmploymentDifficulty = .established ∧
        f.conductsVocationalSkillsTraining = .established ∧
        f.providesEmploymentGuidance = .established) := by
  unfold art37EmploymentSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art37_employment_support_negated_iff (f : EmploymentSupportFacts) :
    art37EmploymentSupport.expected f = .negated ↔
      (f.coordinatesRelevantDepartmentsAndUnits = .negated ∨
        f.subjectHasEmploymentDifficulty = .negated ∨
        f.conductsVocationalSkillsTraining = .negated ∨
        f.providesEmploymentGuidance = .negated) := by
  unfold art37EmploymentSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art37_employment_support_edges :
    art37EmploymentSupport.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art37EmploymentSupport.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art37EmploymentSupport.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art37EmploymentSupport.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art37EmploymentSupport.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art37EmploymentSupport.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第37条：帮助在校学生完成学业 -/

@[legal_model] structure StudentAcademicSupportFacts where
  /-- 社区矫正对象中的在校学生。 -/
  isStudentAmongSubjects : FactStatus
  /-- 帮助完成学业。 -/
  helpsCompleteStudies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37StudentSupport :
    LegalModel (StudentAcademicSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 37 "1"
       "帮助社区矫正对象中的在校学生完成学业。"
     methods := [.literal]
     conclusion := "社区矫正对象中的在校学生 ∧ 帮助完成学业的，第37条学业帮扶要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第37条“帮助社区矫正对象中的在校学生完成学业”的二要件：“在校学生”“完成学业”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正对象中的在校学生，是否帮助完成学业。"] },
   fun f => f.isStudentAmongSubjects.and f.helpsCompleteStudies⟩

theorem art37_student_support_iff (f : StudentAcademicSupportFacts) :
    art37StudentSupport.expected f = .established ↔
      (f.isStudentAmongSubjects = .established ∧
        f.helpsCompleteStudies = .established) := by
  unfold art37StudentSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art37_student_support_negated_iff (f : StudentAcademicSupportFacts) :
    art37StudentSupport.expected f = .negated ↔
      (f.isStudentAmongSubjects = .negated ∨
        f.helpsCompleteStudies = .negated) := by
  unfold art37StudentSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_student_support_edges :
    art37StudentSupport.expected ⟨.established, .established⟩ = .established ∧
    art37StudentSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art37StudentSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art37StudentSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37EmploymentSupport.reading.source.provision.article.base,
        art37EmploymentSupport.reading.source.provision.paragraph),
      (art37StudentSupport.reading.source.provision.article.base,
        art37StudentSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(37, "1"), (37, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.EmploymentSupport
