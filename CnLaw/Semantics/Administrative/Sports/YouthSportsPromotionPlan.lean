import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十四条：青少年和学校体育活动促进计划

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十四条：

国家实行青少年和学校体育活动促进计划，健全青少年和学校体育工作制度，培育、增强青少年体育健身意识，推动青少年和学校体育活动的开展和普及，促进青少年身心健康和体魄强健。

本模块核验第24条：实行青少年和学校体育活动促进计划 ∧ 健全青少年和学校体育工作制度 ∧ 培育、增强青少年体育健身意识 ∧ 推动青少年和学校体育活动的开展和普及 ∧ 促进青少年身心健康和体魄强健 → 第24条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan

open CnLaw CnLaw.Organization

@[legal_model] structure YouthSportsPromotionPlanFacts where
  /-- 国家实行青少年和学校体育活动促进计划。 -/
  implementsYouthAndSchoolSportsPromotionPlan : FactStatus
  /-- 健全青少年和学校体育工作制度。 -/
  improvesYouthAndSchoolSportsWorkSystem : FactStatus
  /-- 培育、增强青少年体育健身意识。 -/
  cultivatesAndStrengthensYouthSportsFitnessAwareness : FactStatus
  /-- 推动青少年和学校体育活动的开展和普及。 -/
  promotesDevelopmentAndPopularizationOfYouthSchoolSports : FactStatus
  /-- 促进青少年身心健康和体魄强健。 -/
  promotesYouthPhysicalAndMentalHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24YouthSportsPromotionPlan :
    LegalModel (YouthSportsPromotionPlanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 24 "1"
       "国家实行青少年和学校体育活动促进计划，健全青少年和学校体育工作制度，培育、增强青少年体育健身意识，推动青少年和学校体育活动的开展和普及，促进青少年身心健康和体魄强健。"
     methods := [.literal]
     conclusion := "实行青少年和学校体育活动促进计划 ∧ 健全青少年和学校体育工作制度 ∧ 培育、增强青少年体育健身意识 ∧ 推动青少年和学校体育活动的开展和普及 ∧ 促进青少年身心健康和体魄强健的，第24条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第24条五项要求：各项要求与青少年身心健康的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行青少年和学校体育活动促进计划，是否健全青少年和学校体育工作制度，是否培育、增强青少年体育健身意识，是否推动青少年和学校体育活动的开展和普及，是否促进青少年身心健康和体魄强健。"] },
   fun f =>
     (((f.implementsYouthAndSchoolSportsPromotionPlan.and
        f.improvesYouthAndSchoolSportsWorkSystem).and
        f.cultivatesAndStrengthensYouthSportsFitnessAwareness).and
        f.promotesDevelopmentAndPopularizationOfYouthSchoolSports).and
        f.promotesYouthPhysicalAndMentalHealth⟩

theorem art24_youth_sports_promotion_plan_iff (f : YouthSportsPromotionPlanFacts) :
    art24YouthSportsPromotionPlan.expected f = .established ↔
      (f.implementsYouthAndSchoolSportsPromotionPlan = .established ∧
        f.improvesYouthAndSchoolSportsWorkSystem = .established ∧
        f.cultivatesAndStrengthensYouthSportsFitnessAwareness = .established ∧
        f.promotesDevelopmentAndPopularizationOfYouthSchoolSports = .established ∧
        f.promotesYouthPhysicalAndMentalHealth = .established) := by
  unfold art24YouthSportsPromotionPlan
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_youth_sports_promotion_plan_negated_iff (f : YouthSportsPromotionPlanFacts) :
    art24YouthSportsPromotionPlan.expected f = .negated ↔
      (f.implementsYouthAndSchoolSportsPromotionPlan = .negated ∨
        f.improvesYouthAndSchoolSportsWorkSystem = .negated ∨
        f.cultivatesAndStrengthensYouthSportsFitnessAwareness = .negated ∨
        f.promotesDevelopmentAndPopularizationOfYouthSchoolSports = .negated ∨
        f.promotesYouthPhysicalAndMentalHealth = .negated) := by
  unfold art24YouthSportsPromotionPlan
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_youth_sports_promotion_plan_edges :
    art24YouthSportsPromotionPlan.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art24YouthSportsPromotionPlan.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art24YouthSportsPromotionPlan.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art24YouthSportsPromotionPlan.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art24YouthSportsPromotionPlan.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art24YouthSportsPromotionPlan.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art24YouthSportsPromotionPlan.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24YouthSportsPromotionPlan.reading.source.provision.article.base,
        art24YouthSportsPromotionPlan.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan
