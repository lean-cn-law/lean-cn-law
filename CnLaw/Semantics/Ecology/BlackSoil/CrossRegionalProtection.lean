import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十四条：粮食主销区参与与跨区域投入保护机制

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十四条：

国家鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护，建立健全黑土地跨区域投入保护机制。

本模块核验第24条两项要求：鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护；建立健全黑土地跨区域投入保护机制。
本模块不认定立法缺陷；粮食主销区、四省区、经济合作方式及跨区域机制，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.CrossRegionalProtection

open CnLaw CnLaw.Organization

@[legal_model] structure Art24Facts where
  /-- 鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护。 -/
  encouragesMajorGrainSalesRegionsToParticipateThroughEconomicCooperation : FactStatus
  /-- 建立健全黑土地跨区域投入保护机制。 -/
  establishesAndImprovesCrossRegionalInvestmentProtectionMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24 :
    LegalModel (Art24Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 24 "1"
       "国家鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护，建立健全黑土地跨区域投入保护机制。"
     methods := [.literal]
     conclusion := "鼓励粮食主销区参与黑土地保护 ∧ 建立健全跨区域投入保护机制 两项均成立的，第24条要求成立。"
     scopeNote := "只核第24条两项要求：粮食主销区、四省区、资金支持与稳定粮食购销关系等经济合作方式及跨区域投入保护机制的认定由外部事实或有权解释核定；“等经济合作方式”为不穷尽列举。"
     externalFacts := ["是否鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护", "是否建立健全黑土地跨区域投入保护机制"] },
   fun f =>
     f.encouragesMajorGrainSalesRegionsToParticipateThroughEconomicCooperation.and
       f.establishesAndImprovesCrossRegionalInvestmentProtectionMechanism⟩

theorem art24_iff (f : Art24Facts) :
    art24.expected f = .established ↔
      (f.encouragesMajorGrainSalesRegionsToParticipateThroughEconomicCooperation = .established ∧
        f.establishesAndImprovesCrossRegionalInvestmentProtectionMechanism = .established) := by
  unfold art24
  simp only [FactStatus.and_eq_established_iff]

theorem art24_negated_iff (f : Art24Facts) :
    art24.expected f = .negated ↔
      (f.encouragesMajorGrainSalesRegionsToParticipateThroughEconomicCooperation = .negated ∨
        f.establishesAndImprovesCrossRegionalInvestmentProtectionMechanism = .negated) := by
  unfold art24
  simp only [FactStatus.and_eq_negated_iff]

theorem art24_edges :
    art24.expected ⟨.established, .established⟩ = .established ∧
    art24.expected ⟨.negated, .established⟩ = .negated ∧
    art24.expected ⟨.established, .negated⟩ = .negated ∧
    art24.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art24.reading.source.provision.article.base,
      art24.reading.source.provision.paragraph) = (24, "1") := rfl

end CnLaw.Semantics.BlackSoil.CrossRegionalProtection
