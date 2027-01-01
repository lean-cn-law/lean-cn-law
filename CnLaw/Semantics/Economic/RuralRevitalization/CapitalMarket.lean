import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十四条：多层次资本市场与农产品期货

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十四条：

国家健全多层次资本市场，多渠道推动涉农企业股权融资，发展并规范债券市场，促进涉农企业利用多种方式融资；丰富农产品期货品种，发挥期货市场价格发现和风险分散功能。

本模块核验第64条六项并列任务：健全多层次资本市场、多渠道推动涉农企业股权融资、发展并规范债券市场、促进涉农企业多种方式融资、丰富农产品期货品种、发挥期货市场价格发现和风险分散功能。
本模块不认定立法缺陷；各项任务是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket

open CnLaw CnLaw.Organization

@[legal_model] structure Art64Facts where
  /-- 健全多层次资本市场。 -/
  improvesMultiTierCapitalMarket : FactStatus
  /-- 多渠道推动涉农企业股权融资。 -/
  promotesEquityFinancingForAgricultureRelatedEnterprisesThroughMultipleChannels : FactStatus
  /-- 发展并规范债券市场。 -/
  developsAndRegulatesBondMarket : FactStatus
  /-- 促进涉农企业利用多种方式融资。 -/
  promotesAgricultureRelatedEnterprisesToFinanceThroughMultipleMethods : FactStatus
  /-- 丰富农产品期货品种。 -/
  enrichesVarietiesOfAgriculturalProductFutures : FactStatus
  /-- 发挥期货市场价格发现和风险分散功能。 -/
  bringsIntoPlayFuturesMarketPriceDiscoveryAndRiskDiversificationFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64 :
    LegalModel (Art64Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 64 "1"
       "国家健全多层次资本市场，多渠道推动涉农企业股权融资，发展并规范债券市场，促进涉农企业利用多种方式融资；丰富农产品期货品种，发挥期货市场价格发现和风险分散功能。"
     methods := [.literal]
     conclusion := "第64条六项任务全部成立的，第64条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第64条六项任务：多层次资本市场、涉农企业股权及多种方式融资、债券市场发展与规范、农产品期货品种及价格发现和风险分散功能的认定由外部事实或有权解释核定。"
     externalFacts := ["是否健全多层次资本市场", "是否多渠道推动涉农企业股权融资", "是否发展并规范债券市场", "是否促进涉农企业利用多种方式融资", "是否丰富农产品期货品种", "是否发挥期货市场价格发现和风险分散功能"] },
   fun f =>
     (((f.improvesMultiTierCapitalMarket.and
        f.promotesEquityFinancingForAgricultureRelatedEnterprisesThroughMultipleChannels).and
        f.developsAndRegulatesBondMarket).and
        (f.promotesAgricultureRelatedEnterprisesToFinanceThroughMultipleMethods.and
          (f.enrichesVarietiesOfAgriculturalProductFutures.and
            f.bringsIntoPlayFuturesMarketPriceDiscoveryAndRiskDiversificationFunctions)))⟩

theorem art64_iff (f : Art64Facts) :
    art64.expected f = .established ↔
      (f.improvesMultiTierCapitalMarket = .established ∧
        f.promotesEquityFinancingForAgricultureRelatedEnterprisesThroughMultipleChannels = .established ∧
        f.developsAndRegulatesBondMarket = .established ∧
        f.promotesAgricultureRelatedEnterprisesToFinanceThroughMultipleMethods = .established ∧
        f.enrichesVarietiesOfAgriculturalProductFutures = .established ∧
        f.bringsIntoPlayFuturesMarketPriceDiscoveryAndRiskDiversificationFunctions = .established) := by
  unfold art64
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art64_negated_iff (f : Art64Facts) :
    art64.expected f = .negated ↔
      (f.improvesMultiTierCapitalMarket = .negated ∨
        f.promotesEquityFinancingForAgricultureRelatedEnterprisesThroughMultipleChannels = .negated ∨
        f.developsAndRegulatesBondMarket = .negated ∨
        f.promotesAgricultureRelatedEnterprisesToFinanceThroughMultipleMethods = .negated ∨
        f.enrichesVarietiesOfAgriculturalProductFutures = .negated ∨
        f.bringsIntoPlayFuturesMarketPriceDiscoveryAndRiskDiversificationFunctions = .negated) := by
  unfold art64
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art64_edges :
    art64.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art64.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art64.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art64.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art64.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art64.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art64.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art64.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art64.reading.source.provision.article.base,
      art64.reading.source.provision.paragraph) = (64, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket
