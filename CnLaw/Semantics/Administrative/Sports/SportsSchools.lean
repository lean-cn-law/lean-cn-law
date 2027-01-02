import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十八条：体育运动学校

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十八条：

各级各类体育运动学校应当对适龄学生依法实施义务教育，并根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。

教育行政部门应当将体育运动学校的文化教育纳入管理范围。

各级人民政府应当在场地、设施、资金、人员等方面对体育运动学校予以支持。

本模块核验第38条：体育运动学校对适龄学生依法实施义务教育 ∧ 根据国务院体育行政部门制定的教学训练大纲开展业余体育训练 ∧ 教育行政部门将体育运动学校的文化教育纳入管理范围 ∧ 各级人民政府在场地、设施、资金、人员等方面予以支持 → 第38条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsSchools

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 38, "1"⟩
  quotation := "各级各类体育运动学校应当对适龄学生依法实施义务教育，并根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 38, "2"⟩
  quotation := "教育行政部门应当将体育运动学校的文化教育纳入管理范围。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 38, "3"⟩
  quotation := "各级人民政府应当在场地、设施、资金、人员等方面对体育运动学校予以支持。"

@[legal_model] structure SportsSchoolsFacts where
  /-- 体育运动学校对适龄学生依法实施义务教育。 -/
  sportsSchoolsImplementCompulsoryEducationForSchoolAgeStudents : FactStatus
  /-- 根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。 -/
  conductAmateurTrainingPerStateCouncilSportsDepartmentSyllabus : FactStatus
  /-- 教育行政部门将体育运动学校的文化教育纳入管理范围。 -/
  educationDepartmentsIncludeCulturalEducationInManagement : FactStatus
  /-- 各级人民政府在场地、设施、资金、人员等方面对体育运动学校予以支持。 -/
  governmentsSupportSportsSchoolsInVenuesFacilitiesFundingAndPersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38SportsSchools :
    LegalModel (SportsSchoolsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定教育行政部门将体育运动学校的文化教育纳入管理范围。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定各级人民政府在场地、设施、资金、人员等方面予以支持。"⟩]
     conclusion := "体育运动学校对适龄学生依法实施义务教育 ∧ 根据教学训练大纲开展业余体育训练 ∧ 教育行政部门将文化教育纳入管理范围 ∧ 各级人民政府予以支持的，第38条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第38条四要件：义务教育实施、教学训练大纲、文化教育管理范围与政府支持的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否体育运动学校对适龄学生依法实施义务教育，是否根据国务院体育行政部门制定的教学训练大纲开展业余体育训练，是否教育行政部门将体育运动学校的文化教育纳入管理范围，是否各级人民政府在场地、设施、资金、人员等方面予以支持。"] },
   fun f =>
     ((f.sportsSchoolsImplementCompulsoryEducationForSchoolAgeStudents.and
        f.conductAmateurTrainingPerStateCouncilSportsDepartmentSyllabus).and
        f.educationDepartmentsIncludeCulturalEducationInManagement).and
        f.governmentsSupportSportsSchoolsInVenuesFacilitiesFundingAndPersonnel⟩

theorem art38_sports_schools_iff (f : SportsSchoolsFacts) :
    art38SportsSchools.expected f = .established ↔
      (f.sportsSchoolsImplementCompulsoryEducationForSchoolAgeStudents = .established ∧
        f.conductAmateurTrainingPerStateCouncilSportsDepartmentSyllabus = .established ∧
        f.educationDepartmentsIncludeCulturalEducationInManagement = .established ∧
        f.governmentsSupportSportsSchoolsInVenuesFacilitiesFundingAndPersonnel = .established) := by
  unfold art38SportsSchools
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art38_sports_schools_negated_iff (f : SportsSchoolsFacts) :
    art38SportsSchools.expected f = .negated ↔
      (f.sportsSchoolsImplementCompulsoryEducationForSchoolAgeStudents = .negated ∨
        f.conductAmateurTrainingPerStateCouncilSportsDepartmentSyllabus = .negated ∨
        f.educationDepartmentsIncludeCulturalEducationInManagement = .negated ∨
        f.governmentsSupportSportsSchoolsInVenuesFacilitiesFundingAndPersonnel = .negated) := by
  unfold art38SportsSchools
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art38_sports_schools_edges :
    art38SportsSchools.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art38SportsSchools.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art38SportsSchools.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art38SportsSchools.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art38SportsSchools.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art38SportsSchools.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art38_supporting_provisions :
    (paragraph2Text.provision.article.base = 38 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 38 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art38SportsSchools.reading.source.provision.article.base,
        art38SportsSchools.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(38, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsSchools
