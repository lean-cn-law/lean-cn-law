import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十九条：体育科目学业水平考试

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十九条：

国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。

病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。

本模块核验第29条：将体育科目纳入初中、高中学业水平考试范围 ∧ 建立符合学科特点的考核机制 ∧ 对病残等特殊体质学生的体育科目考核充分考虑其身体状况 → 第29条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 29, "1"⟩
  quotation := "国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 29, "2"⟩
  quotation := "病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。"

@[legal_model] structure SportsSubjectExaminationFacts where
  /-- 将体育科目纳入初中、高中学业水平考试范围。 -/
  includesSportsSubjectInAcademicLevelExaminations : FactStatus
  /-- 建立符合学科特点的考核机制。 -/
  establishesAssessmentMechanismFittingSubjectCharacteristics : FactStatus
  /-- 对病残等特殊体质学生的体育科目考核充分考虑其身体状况。 -/
  fullyConsidersPhysicalConditionOfStudentsWithSpecialPhysique : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29SportsSubjectExamination :
    LegalModel (SportsSubjectExaminationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定病残等特殊体质学生的体育科目考核应充分考虑其身体状况。"⟩]
     conclusion := "将体育科目纳入初中、高中学业水平考试范围 ∧ 建立符合学科特点的考核机制 ∧ 对病残等特殊体质学生的体育科目考核充分考虑其身体状况的，第29条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第29条三要件：学业水平考试范围、考核机制与特殊体质学生身体状况考虑的认定由外部事实或有权解释核定。"
     externalFacts := ["是否将体育科目纳入初中、高中学业水平考试范围，是否建立符合学科特点的考核机制，是否对病残等特殊体质学生的体育科目考核充分考虑其身体状况。"] },
   fun f =>
     (f.includesSportsSubjectInAcademicLevelExaminations.and
        f.establishesAssessmentMechanismFittingSubjectCharacteristics).and
        f.fullyConsidersPhysicalConditionOfStudentsWithSpecialPhysique⟩

theorem art29_sports_subject_examination_iff (f : SportsSubjectExaminationFacts) :
    art29SportsSubjectExamination.expected f = .established ↔
      (f.includesSportsSubjectInAcademicLevelExaminations = .established ∧
        f.establishesAssessmentMechanismFittingSubjectCharacteristics = .established ∧
        f.fullyConsidersPhysicalConditionOfStudentsWithSpecialPhysique = .established) := by
  unfold art29SportsSubjectExamination
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_sports_subject_examination_negated_iff (f : SportsSubjectExaminationFacts) :
    art29SportsSubjectExamination.expected f = .negated ↔
      (f.includesSportsSubjectInAcademicLevelExaminations = .negated ∨
        f.establishesAssessmentMechanismFittingSubjectCharacteristics = .negated ∨
        f.fullyConsidersPhysicalConditionOfStudentsWithSpecialPhysique = .negated) := by
  unfold art29SportsSubjectExamination
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_sports_subject_examination_edges :
    art29SportsSubjectExamination.expected ⟨.established, .established, .established⟩ = .established ∧
    art29SportsSubjectExamination.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art29SportsSubjectExamination.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art29SportsSubjectExamination.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29SportsSubjectExamination.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art29_supporting_provision :
    paragraph2Text.provision.article.base = 29 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29SportsSubjectExamination.reading.source.provision.article.base,
        art29SportsSubjectExamination.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(29, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination
