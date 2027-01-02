import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十九条：体育产业发展规划与工作协调机制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十九条：

国家制定体育产业发展规划，扩大体育产业规模，增强体育产业活力，促进体育产业高质量发展，满足人民群众多样化体育需求。

县级以上人民政府应当建立政府多部门合作的体育产业发展工作协调机制。

本模块核验第69条：国家制定体育产业发展规划 ∧ 扩大体育产业规模 ∧ 增强体育产业活力 ∧ 促进体育产业高质量发展 ∧ 满足人民群众多样化体育需求 ∧ 县级以上人民政府建立多部门合作的体育产业发展工作协调机制 → 第69条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustryDevelopmentPlan

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 69, "1"⟩
  quotation := "国家制定体育产业发展规划，扩大体育产业规模，增强体育产业活力，促进体育产业高质量发展，满足人民群众多样化体育需求。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 69, "2"⟩
  quotation := "县级以上人民政府应当建立政府多部门合作的体育产业发展工作协调机制。"

@[legal_model] structure SportsIndustryDevelopmentPlanFacts where
  /-- 国家制定体育产业发展规划。 -/
  formulatesSportsIndustryDevelopmentPlan : FactStatus
  /-- 扩大体育产业规模。 -/
  expandsSportsIndustryScale : FactStatus
  /-- 增强体育产业活力。 -/
  enhancesSportsIndustryVitality : FactStatus
  /-- 促进体育产业高质量发展。 -/
  promotesHighQualityDevelopmentOfSportsIndustry : FactStatus
  /-- 满足人民群众多样化体育需求。 -/
  meetsDiverseSportsNeedsOfThePeople : FactStatus
  /-- 县级以上人民政府建立政府多部门合作的体育产业发展工作协调机制。 -/
  governmentsEstablishMultiDepartmentCoordinationMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69SportsIndustryDevelopmentPlan :
    LegalModel (SportsIndustryDevelopmentPlanFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定县级以上人民政府建立多部门合作的体育产业发展工作协调机制。"⟩]
     conclusion := "制定体育产业发展规划 ∧ 扩大产业规模 ∧ 增强产业活力 ∧ 促进高质量发展 ∧ 满足多样化体育需求 ∧ 县级以上政府建立多部门合作协调机制的，第69条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第69条六要件：产业规划、规模、活力、高质量发展、多样化需求与协调机制的认定由外部事实或有权解释核定。"
     externalFacts := ["是否制定体育产业发展规划，是否扩大产业规模，是否增强产业活力，是否促进高质量发展，是否满足多样化体育需求，是否县级以上人民政府建立多部门合作协调机制。"] },
   fun f =>
     (((((f.formulatesSportsIndustryDevelopmentPlan.and
        f.expandsSportsIndustryScale).and
        f.enhancesSportsIndustryVitality).and
        f.promotesHighQualityDevelopmentOfSportsIndustry).and
        f.meetsDiverseSportsNeedsOfThePeople).and
        f.governmentsEstablishMultiDepartmentCoordinationMechanism)⟩

theorem art69_sports_industry_development_plan_iff (f : SportsIndustryDevelopmentPlanFacts) :
    art69SportsIndustryDevelopmentPlan.expected f = .established ↔
      (f.formulatesSportsIndustryDevelopmentPlan = .established ∧
        f.expandsSportsIndustryScale = .established ∧
        f.enhancesSportsIndustryVitality = .established ∧
        f.promotesHighQualityDevelopmentOfSportsIndustry = .established ∧
        f.meetsDiverseSportsNeedsOfThePeople = .established ∧
        f.governmentsEstablishMultiDepartmentCoordinationMechanism = .established) := by
  unfold art69SportsIndustryDevelopmentPlan
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art69_sports_industry_development_plan_negated_iff (f : SportsIndustryDevelopmentPlanFacts) :
    art69SportsIndustryDevelopmentPlan.expected f = .negated ↔
      (f.formulatesSportsIndustryDevelopmentPlan = .negated ∨
        f.expandsSportsIndustryScale = .negated ∨
        f.enhancesSportsIndustryVitality = .negated ∨
        f.promotesHighQualityDevelopmentOfSportsIndustry = .negated ∨
        f.meetsDiverseSportsNeedsOfThePeople = .negated ∨
        f.governmentsEstablishMultiDepartmentCoordinationMechanism = .negated) := by
  unfold art69SportsIndustryDevelopmentPlan
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art69_sports_industry_development_plan_edges :
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art69SportsIndustryDevelopmentPlan.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art69_supporting_provision :
    paragraph2Text.provision.article.base = 69 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art69SportsIndustryDevelopmentPlan.reading.source.provision.article.base,
        art69SportsIndustryDevelopmentPlan.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(69, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustryDevelopmentPlan
