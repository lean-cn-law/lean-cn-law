import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三条：体育事业纳入国民经济和社会发展规划

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三条：

县级以上人民政府应当将体育事业纳入国民经济和社会发展规划。

本模块核验第3条：县级以上人民政府 ∧ 将体育事业纳入国民经济和社会发展规划 → 第3条要求成立。
“县级以上人民政府”“将体育事业纳入国民经济和社会发展规划”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.DevelopmentPlan

open CnLaw CnLaw.Organization

@[legal_model] structure DevelopmentPlanFacts where
  /-- 县级以上人民政府。 -/
  isCountyLevelOrAbovePeopleGovernment : FactStatus
  /-- 将体育事业纳入国民经济和社会发展规划。 -/
  includesSportsInNationalEconomyAndSocialDevelopmentPlan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3DevelopmentPlan :
    LegalModel (DevelopmentPlanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 3 "1"
       "县级以上人民政府应当将体育事业纳入国民经济和社会发展规划。"
     methods := [.literal]
     conclusion := "县级以上人民政府 ∧ 将体育事业纳入国民经济和社会发展规划的，第3条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条两要件：“县级以上人民政府”与“将体育事业纳入国民经济和社会发展规划”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上人民政府，是否将体育事业纳入国民经济和社会发展规划。"] },
   fun f =>
     f.isCountyLevelOrAbovePeopleGovernment.and
       f.includesSportsInNationalEconomyAndSocialDevelopmentPlan⟩

theorem art3_development_plan_iff (f : DevelopmentPlanFacts) :
    art3DevelopmentPlan.expected f = .established ↔
      (f.isCountyLevelOrAbovePeopleGovernment = .established ∧
        f.includesSportsInNationalEconomyAndSocialDevelopmentPlan = .established) := by
  unfold art3DevelopmentPlan
  simp only [FactStatus.and_eq_established_iff]

theorem art3_development_plan_negated_iff (f : DevelopmentPlanFacts) :
    art3DevelopmentPlan.expected f = .negated ↔
      (f.isCountyLevelOrAbovePeopleGovernment = .negated ∨
        f.includesSportsInNationalEconomyAndSocialDevelopmentPlan = .negated) := by
  unfold art3DevelopmentPlan
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_development_plan_edges :
    art3DevelopmentPlan.expected ⟨.established, .established⟩ = .established ∧
    art3DevelopmentPlan.expected ⟨.negated, .established⟩ = .negated ∧
    art3DevelopmentPlan.expected ⟨.established, .negated⟩ = .negated ∧
    art3DevelopmentPlan.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3DevelopmentPlan.reading.source.provision.article.base,
        art3DevelopmentPlan.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.DevelopmentPlan
