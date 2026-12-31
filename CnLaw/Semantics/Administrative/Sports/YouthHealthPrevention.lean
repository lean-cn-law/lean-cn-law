import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十六条：青少年体育活动与健康防控

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十六条：

教育行政部门、体育行政部门和学校应当组织、引导青少年参加体育活动，预防和控制青少年近视、肥胖等不良健康状况，家庭应当予以配合。

本模块核验第36条：教育、体育行政部门和学校组织、引导青少年参加体育活动 ∧ 预防和控制青少年近视、肥胖等不良健康状况 ∧ 家庭予以配合 → 第36条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention

open CnLaw CnLaw.Organization

@[legal_model] structure YouthHealthPreventionFacts where
  /-- 教育行政部门、体育行政部门和学校组织、引导青少年参加体育活动。 -/
  departmentsAndSchoolsOrganizeAndGuideYouthSports : FactStatus
  /-- 预防和控制青少年近视、肥胖等不良健康状况。 -/
  preventAndControlMyopiaObesityAndOtherAdverseConditions : FactStatus
  /-- 家庭予以配合。 -/
  familiesProvideCooperation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36YouthHealthPrevention :
    LegalModel (YouthHealthPreventionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 36 "1"
       "教育行政部门、体育行政部门和学校应当组织、引导青少年参加体育活动，预防和控制青少年近视、肥胖等不良健康状况，家庭应当予以配合。"
     methods := [.literal]
     conclusion := "教育、体育行政部门和学校组织、引导青少年参加体育活动 ∧ 预防和控制青少年近视、肥胖等不良健康状况 ∧ 家庭予以配合的，第36条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第36条三要件：组织引导、健康防控与家庭配合的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否教育、体育行政部门和学校组织、引导青少年参加体育活动，是否预防和控制青少年近视、肥胖等不良健康状况，是否家庭予以配合。"] },
   fun f =>
     (f.departmentsAndSchoolsOrganizeAndGuideYouthSports.and
        f.preventAndControlMyopiaObesityAndOtherAdverseConditions).and
        f.familiesProvideCooperation⟩

theorem art36_youth_health_prevention_iff (f : YouthHealthPreventionFacts) :
    art36YouthHealthPrevention.expected f = .established ↔
      (f.departmentsAndSchoolsOrganizeAndGuideYouthSports = .established ∧
        f.preventAndControlMyopiaObesityAndOtherAdverseConditions = .established ∧
        f.familiesProvideCooperation = .established) := by
  unfold art36YouthHealthPrevention
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art36_youth_health_prevention_negated_iff (f : YouthHealthPreventionFacts) :
    art36YouthHealthPrevention.expected f = .negated ↔
      (f.departmentsAndSchoolsOrganizeAndGuideYouthSports = .negated ∨
        f.preventAndControlMyopiaObesityAndOtherAdverseConditions = .negated ∨
        f.familiesProvideCooperation = .negated) := by
  unfold art36YouthHealthPrevention
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art36_youth_health_prevention_edges :
    art36YouthHealthPrevention.expected ⟨.established, .established, .established⟩ = .established ∧
    art36YouthHealthPrevention.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art36YouthHealthPrevention.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art36YouthHealthPrevention.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art36YouthHealthPrevention.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art36YouthHealthPrevention.reading.source.provision.article.base,
        art36YouthHealthPrevention.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(36, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention
