import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十一条：体育产业

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十一条：

国家支持体育产业发展，完善体育产业体系，规范体育市场秩序，鼓励扩大体育市场供给，拓宽体育产业投融资渠道，促进体育消费。

本模块核验第11条：支持体育产业发展 ∧ 完善体育产业体系 ∧ 规范体育市场秩序 ∧ 鼓励扩大体育市场供给 ∧ 拓宽体育产业投融资渠道 ∧ 促进体育消费 → 第11条要求成立。
各项举措的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustry

open CnLaw CnLaw.Organization

@[legal_model] structure SportsIndustryFacts where
  /-- 国家支持体育产业发展。 -/
  supportsSportsIndustryDevelopment : FactStatus
  /-- 完善体育产业体系。 -/
  improvesSportsIndustrySystem : FactStatus
  /-- 规范体育市场秩序。 -/
  regulatesSportsMarketOrder : FactStatus
  /-- 鼓励扩大体育市场供给。 -/
  encouragesExpandingSportsMarketSupply : FactStatus
  /-- 拓宽体育产业投融资渠道。 -/
  broadensSportsIndustryFinancingChannels : FactStatus
  /-- 促进体育消费。 -/
  promotesSportsConsumption : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11SportsIndustry :
    LegalModel (SportsIndustryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 11 "1"
       "国家支持体育产业发展，完善体育产业体系，规范体育市场秩序，鼓励扩大体育市场供给，拓宽体育产业投融资渠道，促进体育消费。"
     methods := [.literal]
     conclusion := "支持体育产业发展 ∧ 完善体育产业体系 ∧ 规范体育市场秩序 ∧ 鼓励扩大体育市场供给 ∧ 拓宽体育产业投融资渠道 ∧ 促进体育消费的，第11条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第11条六项举措：各项举措的认定由外部事实或有权解释核定。"
     externalFacts := ["是否支持体育产业发展，是否完善体育产业体系，是否规范体育市场秩序，是否鼓励扩大体育市场供给，是否拓宽体育产业投融资渠道，是否促进体育消费。"] },
   fun f =>
     ((((f.supportsSportsIndustryDevelopment.and
        f.improvesSportsIndustrySystem).and
        f.regulatesSportsMarketOrder).and
        f.encouragesExpandingSportsMarketSupply).and
        f.broadensSportsIndustryFinancingChannels).and
        f.promotesSportsConsumption⟩

theorem art11_sports_industry_iff (f : SportsIndustryFacts) :
    art11SportsIndustry.expected f = .established ↔
      (f.supportsSportsIndustryDevelopment = .established ∧
        f.improvesSportsIndustrySystem = .established ∧
        f.regulatesSportsMarketOrder = .established ∧
        f.encouragesExpandingSportsMarketSupply = .established ∧
        f.broadensSportsIndustryFinancingChannels = .established ∧
        f.promotesSportsConsumption = .established) := by
  unfold art11SportsIndustry
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_sports_industry_negated_iff (f : SportsIndustryFacts) :
    art11SportsIndustry.expected f = .negated ↔
      (f.supportsSportsIndustryDevelopment = .negated ∨
        f.improvesSportsIndustrySystem = .negated ∨
        f.regulatesSportsMarketOrder = .negated ∨
        f.encouragesExpandingSportsMarketSupply = .negated ∨
        f.broadensSportsIndustryFinancingChannels = .negated ∨
        f.promotesSportsConsumption = .negated) := by
  unfold art11SportsIndustry
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_sports_industry_edges :
    art11SportsIndustry.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art11SportsIndustry.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art11SportsIndustry.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11SportsIndustry.reading.source.provision.article.base,
        art11SportsIndustry.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustry
