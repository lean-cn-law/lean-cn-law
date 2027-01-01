import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十五条：社会资本、保险业务与合作社利益联结

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十五条分三款：

第一款：国家按照政策支持、社会参与、市场化运作的原则，鼓励社会资本投入黑土地保护活动，并保护投资者的合法权益。

第二款：国家鼓励保险机构开展黑土地保护相关保险业务。

第三款：国家支持农民专业合作社、企业等以多种方式与农户建立利益联结机制和社会化服务机制，发展适度规模经营，推动农产品品质提升、品牌打造和标准化生产，提高黑土地产出效益。

本模块按三款分别建模：第1款三项原则、鼓励社会资本投入及保护投资者权益五项合取；第2款鼓励保险机构开展黑土地保护相关保险业务两项合取；第3款五项支持任务合取。
本模块不认定立法缺陷；社会资本、保险业务、利益联结及规模经营的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.MarketAndSocialParticipation

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 按照政策支持原则。 -/
  adheresToPolicySupportPrinciple : FactStatus
  /-- 按照社会参与原则。 -/
  adheresToSocialParticipationPrinciple : FactStatus
  /-- 按照市场化运作原则。 -/
  adheresToMarketOrientedOperationPrinciple : FactStatus
  /-- 鼓励社会资本投入黑土地保护活动。 -/
  encouragesSocialCapitalInvestmentInBlackSoilProtectionActivities : FactStatus
  /-- 保护投资者的合法权益。 -/
  protectsInvestorsLegitimateRightsAndInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 25 "1"
       "国家按照政策支持、社会参与、市场化运作的原则，鼓励社会资本投入黑土地保护活动，并保护投资者的合法权益。"
     methods := [.literal]
     conclusion := "第25条第1款五项要求全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第25条第1款三项原则、鼓励社会资本投入及保护投资者权益：政策支持、社会参与、市场化运作原则及投资者权益的认定由外部事实或有权解释核定。"
     externalFacts := ["是否按照政策支持原则", "是否按照社会参与原则", "是否按照市场化运作原则", "是否鼓励社会资本投入黑土地保护活动", "是否保护投资者的合法权益"] },
   fun f =>
     ((f.adheresToPolicySupportPrinciple.and
        f.adheresToSocialParticipationPrinciple).and
        (f.adheresToMarketOrientedOperationPrinciple.and
          f.encouragesSocialCapitalInvestmentInBlackSoilProtectionActivities)).and
        f.protectsInvestorsLegitimateRightsAndInterests⟩

theorem art25_paragraph1_iff (f : Paragraph1Facts) :
    art25Paragraph1.expected f = .established ↔
      (f.adheresToPolicySupportPrinciple = .established ∧
        f.adheresToSocialParticipationPrinciple = .established ∧
        f.adheresToMarketOrientedOperationPrinciple = .established ∧
        f.encouragesSocialCapitalInvestmentInBlackSoilProtectionActivities = .established ∧
        f.protectsInvestorsLegitimateRightsAndInterests = .established) := by
  unfold art25Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_paragraph1_negated_iff (f : Paragraph1Facts) :
    art25Paragraph1.expected f = .negated ↔
      (f.adheresToPolicySupportPrinciple = .negated ∨
        f.adheresToSocialParticipationPrinciple = .negated ∨
        f.adheresToMarketOrientedOperationPrinciple = .negated ∨
        f.encouragesSocialCapitalInvestmentInBlackSoilProtectionActivities = .negated ∨
        f.protectsInvestorsLegitimateRightsAndInterests = .negated) := by
  unfold art25Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_paragraph1_edges :
    art25Paragraph1.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art25Paragraph1.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art25Paragraph1.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art25Paragraph1.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art25Paragraph1.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art25Paragraph1.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art25Paragraph1.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 鼓励保险机构开展保险业务。 -/
  encouragesInsuranceInstitutionsToCarryOutInsuranceBusiness : FactStatus
  /-- 所鼓励开展的业务与黑土地保护相关。 -/
  insuranceBusinessIsRelatedToBlackSoilProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 25 "2"
       "国家鼓励保险机构开展黑土地保护相关保险业务。"
     methods := [.literal]
     conclusion := "鼓励保险机构开展保险业务 ∧ 该业务与黑土地保护相关 两项均成立 → 第25条第2款要求成立。"
     scopeNote := "只核第25条第2款鼓励保险机构开展黑土地保护相关保险业务：保险机构、鼓励及业务相关性认定由外部事实或有权解释核定；鼓励性规范非强制投保。"
     externalFacts := ["是否鼓励保险机构开展保险业务", "所鼓励开展的保险业务是否与黑土地保护相关"] },
   fun f =>
     f.encouragesInsuranceInstitutionsToCarryOutInsuranceBusiness.and
       f.insuranceBusinessIsRelatedToBlackSoilProtection⟩

theorem art25_paragraph2_iff (f : Paragraph2Facts) :
    art25Paragraph2.expected f = .established ↔
      (f.encouragesInsuranceInstitutionsToCarryOutInsuranceBusiness = .established ∧
        f.insuranceBusinessIsRelatedToBlackSoilProtection = .established) := by
  unfold art25Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art25_paragraph2_negated_iff (f : Paragraph2Facts) :
    art25Paragraph2.expected f = .negated ↔
      (f.encouragesInsuranceInstitutionsToCarryOutInsuranceBusiness = .negated ∨
        f.insuranceBusinessIsRelatedToBlackSoilProtection = .negated) := by
  unfold art25Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art25_paragraph2_edges :
    art25Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art25Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art25Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art25Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 支持农民专业合作社、企业等以多种方式与农户建立利益联结机制。 -/
  supportsEstablishmentOfBenefitLinkingMechanismWithFarmers : FactStatus
  /-- 支持建立社会化服务机制。 -/
  supportsEstablishmentOfSocializedServiceMechanism : FactStatus
  /-- 发展适度规模经营。 -/
  developsAppropriatelyScaledOperations : FactStatus
  /-- 推动农产品品质提升、品牌打造和标准化生产。 -/
  promotesQualityImprovementBrandBuildingAndStandardizedProduction : FactStatus
  /-- 提高黑土地产出效益。 -/
  improvesBlackSoilOutputEfficiency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 25 "3"
       "国家支持农民专业合作社、企业等以多种方式与农户建立利益联结机制和社会化服务机制，发展适度规模经营，推动农产品品质提升、品牌打造和标准化生产，提高黑土地产出效益。"
     methods := [.literal]
     conclusion := "第25条第3款五项支持任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第25条第3款五项任务：利益联结机制、社会化服务机制、适度规模经营、品质品牌标准化生产及产出效益的认定由外部事实或有权解释核定；“农民专业合作社、企业等”为不穷尽列举。"
     externalFacts := ["是否支持与农户建立利益联结机制", "是否支持建立社会化服务机制", "是否发展适度规模经营", "是否推动农产品品质提升、品牌打造和标准化生产", "是否提高黑土地产出效益"] },
   fun f =>
     ((f.supportsEstablishmentOfBenefitLinkingMechanismWithFarmers.and
        f.supportsEstablishmentOfSocializedServiceMechanism).and
        (f.developsAppropriatelyScaledOperations.and
          f.promotesQualityImprovementBrandBuildingAndStandardizedProduction)).and
        f.improvesBlackSoilOutputEfficiency⟩

theorem art25_paragraph3_iff (f : Paragraph3Facts) :
    art25Paragraph3.expected f = .established ↔
      (f.supportsEstablishmentOfBenefitLinkingMechanismWithFarmers = .established ∧
        f.supportsEstablishmentOfSocializedServiceMechanism = .established ∧
        f.developsAppropriatelyScaledOperations = .established ∧
        f.promotesQualityImprovementBrandBuildingAndStandardizedProduction = .established ∧
        f.improvesBlackSoilOutputEfficiency = .established) := by
  unfold art25Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_paragraph3_negated_iff (f : Paragraph3Facts) :
    art25Paragraph3.expected f = .negated ↔
      (f.supportsEstablishmentOfBenefitLinkingMechanismWithFarmers = .negated ∨
        f.supportsEstablishmentOfSocializedServiceMechanism = .negated ∨
        f.developsAppropriatelyScaledOperations = .negated ∨
        f.promotesQualityImprovementBrandBuildingAndStandardizedProduction = .negated ∨
        f.improvesBlackSoilOutputEfficiency = .negated) := by
  unfold art25Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_paragraph3_edges :
    art25Paragraph3.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art25Paragraph3.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art25Paragraph3.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art25Paragraph3.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art25Paragraph3.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art25Paragraph3.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art25Paragraph3.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25Paragraph1.reading.source.provision.article.base,
        art25Paragraph1.reading.source.provision.paragraph),
     (art25Paragraph2.reading.source.provision.article.base,
        art25Paragraph2.reading.source.provision.paragraph),
     (art25Paragraph3.reading.source.provision.article.base,
        art25Paragraph3.reading.source.provision.paragraph)] =
      [(25, "1"), (25, "2"), (25, "3")] := rfl

end CnLaw.Semantics.BlackSoil.MarketAndSocialParticipation
