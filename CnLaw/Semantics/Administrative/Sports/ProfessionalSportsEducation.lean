import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十九条：体育专业教育

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十九条：

国家发展体育专业教育，鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才，鼓励社会力量依法开展体育专业教育。

本模块核验第89条：国家发展体育专业教育 ∧ 鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才 ∧ 鼓励社会力量依法开展体育专业教育 → 第89条要求成立。
各项教育与培养的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation

open CnLaw CnLaw.Organization

@[legal_model] structure ProfessionalSportsEducationFacts where
  /-- 国家发展体育专业教育。 -/
  stateDevelopsProfessionalSportsEducation : FactStatus
  /-- 鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才。 -/
  encouragesQualifiedUniversitiesToCultivateSportsProfessionals : FactStatus
  /-- 鼓励社会力量依法开展体育专业教育。 -/
  encouragesSocialForcesToConductProfessionalSportsEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art89ProfessionalSportsEducation :
    LegalModel (ProfessionalSportsEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 89 "1"
       "国家发展体育专业教育，鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才，鼓励社会力量依法开展体育专业教育。"
     methods := [.literal]
     conclusion := "国家发展体育专业教育 ∧ 鼓励高等学校培养教练员、裁判员、体育教师等各类体育专业人才 ∧ 鼓励社会力量依法开展体育专业教育的，第89条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第89条三要件：专业教育、高校培养与社会力量办学的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否国家发展体育专业教育，是否鼓励有条件的高等学校培养教练员、裁判员、体育教师等专业人才，是否鼓励社会力量依法开展体育专业教育。"] },
   fun f =>
     (f.stateDevelopsProfessionalSportsEducation.and
        f.encouragesQualifiedUniversitiesToCultivateSportsProfessionals).and
        f.encouragesSocialForcesToConductProfessionalSportsEducation⟩

theorem art89_professional_sports_education_iff (f : ProfessionalSportsEducationFacts) :
    art89ProfessionalSportsEducation.expected f = .established ↔
      (f.stateDevelopsProfessionalSportsEducation = .established ∧
        f.encouragesQualifiedUniversitiesToCultivateSportsProfessionals = .established ∧
        f.encouragesSocialForcesToConductProfessionalSportsEducation = .established) := by
  unfold art89ProfessionalSportsEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art89_professional_sports_education_negated_iff (f : ProfessionalSportsEducationFacts) :
    art89ProfessionalSportsEducation.expected f = .negated ↔
      (f.stateDevelopsProfessionalSportsEducation = .negated ∨
        f.encouragesQualifiedUniversitiesToCultivateSportsProfessionals = .negated ∨
        f.encouragesSocialForcesToConductProfessionalSportsEducation = .negated) := by
  unfold art89ProfessionalSportsEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art89_professional_sports_education_edges :
    art89ProfessionalSportsEducation.expected ⟨.established, .established, .established⟩ = .established ∧
    art89ProfessionalSportsEducation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art89ProfessionalSportsEducation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art89ProfessionalSportsEducation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art89ProfessionalSportsEducation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art89ProfessionalSportsEducation.reading.source.provision.article.base,
        art89ProfessionalSportsEducation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(89, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation
