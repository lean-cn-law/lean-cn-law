import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十九条：反兴奋剂科学技术研究与推广

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十九条：

国家鼓励开展反兴奋剂科学技术研究，推广先进的反兴奋剂技术、设备和方法。

本模块核验第59条：国家鼓励开展反兴奋剂科学技术研究 ∧ 推广先进的反兴奋剂技术、设备和方法 → 第59条要求成立。
研究推广的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AntiDopingResearch

open CnLaw CnLaw.Organization

@[legal_model] structure AntiDopingResearchFacts where
  /-- 国家鼓励开展反兴奋剂科学技术研究。 -/
  stateEncouragesAntiDopingScienceAndTechnologyResearch : FactStatus
  /-- 推广先进的反兴奋剂技术、设备和方法。 -/
  promotesAdvancedAntiDopingTechnologiesEquipmentAndMethods : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art59AntiDopingResearch :
    LegalModel (AntiDopingResearchFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 59 "1"
       "国家鼓励开展反兴奋剂科学技术研究，推广先进的反兴奋剂技术、设备和方法。"
     methods := [.literal]
     conclusion := "国家鼓励开展反兴奋剂科学技术研究 ∧ 推广先进的反兴奋剂技术、设备和方法的，第59条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第59条两要件：科学研究与先进技术设备方法推广的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家鼓励开展反兴奋剂科学技术研究，是否推广先进的反兴奋剂技术、设备和方法。"] },
   fun f =>
     f.stateEncouragesAntiDopingScienceAndTechnologyResearch.and
       f.promotesAdvancedAntiDopingTechnologiesEquipmentAndMethods⟩

theorem art59_anti_doping_research_iff (f : AntiDopingResearchFacts) :
    art59AntiDopingResearch.expected f = .established ↔
      (f.stateEncouragesAntiDopingScienceAndTechnologyResearch = .established ∧
        f.promotesAdvancedAntiDopingTechnologiesEquipmentAndMethods = .established) := by
  unfold art59AntiDopingResearch
  simp only [FactStatus.and_eq_established_iff]

theorem art59_anti_doping_research_negated_iff (f : AntiDopingResearchFacts) :
    art59AntiDopingResearch.expected f = .negated ↔
      (f.stateEncouragesAntiDopingScienceAndTechnologyResearch = .negated ∨
        f.promotesAdvancedAntiDopingTechnologiesEquipmentAndMethods = .negated) := by
  unfold art59AntiDopingResearch
  simp only [FactStatus.and_eq_negated_iff]

theorem art59_anti_doping_research_edges :
    art59AntiDopingResearch.expected ⟨.established, .established⟩ = .established ∧
    art59AntiDopingResearch.expected ⟨.negated, .established⟩ = .negated ∧
    art59AntiDopingResearch.expected ⟨.established, .negated⟩ = .negated ∧
    art59AntiDopingResearch.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art59AntiDopingResearch.reading.source.provision.article.base,
        art59AntiDopingResearch.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(59, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AntiDopingResearch
