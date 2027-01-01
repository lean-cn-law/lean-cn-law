import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十二条：专项资金与乡村振兴基金

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十二条分三款：

第一款：县级以上人民政府设立的相关专项资金、基金应当按照规定加强对乡村振兴的支持。

第二款：国家支持以市场化方式设立乡村振兴基金，重点支持乡村产业发展和公共基础设施建设。

第三款：县级以上地方人民政府应当优化乡村营商环境，鼓励创新投融资方式，引导社会资本投向乡村。

本模块按款分别建模：第1款按规定与加强支持两项合取；第2款以市场化方式设立基金与重点支持领域两项合取；第3款优化营商环境、鼓励创新投融资方式、引导社会资本三项合取。
本模块不认定立法缺陷；各项要求是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 相关专项资金、基金按照规定管理使用。 -/
  managesAndUsesSpecialFundsAndFundsAccordingToRegulations : FactStatus
  /-- 加强对乡村振兴的支持。 -/
  strengthensSupportForRuralRevitalization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 62 "1"
       "县级以上人民政府设立的相关专项资金、基金应当按照规定加强对乡村振兴的支持。"
     methods := [.literal]
     conclusion := "第62条第1款按规定管理使用 ∧ 加强对乡村振兴的支持 均成立 → 第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第62条第1款两项要求：相关专项资金、基金的范围及“按照规定”“加强支持”的认定由外部事实或有权解释核定；本条主体为县级以上人民政府，不另作主体类型门控。"
     externalFacts := ["相关专项资金、基金是否按照规定管理使用", "是否加强对乡村振兴的支持"] },
   fun f =>
     f.managesAndUsesSpecialFundsAndFundsAccordingToRegulations.and
       f.strengthensSupportForRuralRevitalization⟩

theorem art62_paragraph1_iff (f : Paragraph1Facts) :
    art62Paragraph1.expected f = .established ↔
      (f.managesAndUsesSpecialFundsAndFundsAccordingToRegulations = .established ∧
        f.strengthensSupportForRuralRevitalization = .established) := by
  unfold art62Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art62_paragraph1_negated_iff (f : Paragraph1Facts) :
    art62Paragraph1.expected f = .negated ↔
      (f.managesAndUsesSpecialFundsAndFundsAccordingToRegulations = .negated ∨
        f.strengthensSupportForRuralRevitalization = .negated) := by
  unfold art62Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art62_paragraph1_edges :
    art62Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art62Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art62Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art62Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 支持以市场化方式设立乡村振兴基金。 -/
  supportsEstablishmentOfRuralRevitalizationFundsInMarketOrientedManner : FactStatus
  /-- 重点支持乡村产业发展和公共基础设施建设。 -/
  focusesSupportOnRuralIndustryDevelopmentAndPublicInfrastructureConstruction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 62 "2"
       "国家支持以市场化方式设立乡村振兴基金，重点支持乡村产业发展和公共基础设施建设。"
     methods := [.literal]
     conclusion := "第62条第2款支持市场化设立基金 ∧ 重点支持乡村产业和公共基础设施 均成立 → 第2款要求成立。"
     scopeNote := "只核第62条第2款两项要求：以市场化方式设立基金、重点支持乡村产业发展和公共基础设施建设的认定由外部事实或有权解释核定。"
     externalFacts := ["是否支持以市场化方式设立乡村振兴基金", "是否重点支持乡村产业发展和公共基础设施建设"] },
   fun f =>
     f.supportsEstablishmentOfRuralRevitalizationFundsInMarketOrientedManner.and
       f.focusesSupportOnRuralIndustryDevelopmentAndPublicInfrastructureConstruction⟩

theorem art62_paragraph2_iff (f : Paragraph2Facts) :
    art62Paragraph2.expected f = .established ↔
      (f.supportsEstablishmentOfRuralRevitalizationFundsInMarketOrientedManner = .established ∧
        f.focusesSupportOnRuralIndustryDevelopmentAndPublicInfrastructureConstruction = .established) := by
  unfold art62Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art62_paragraph2_negated_iff (f : Paragraph2Facts) :
    art62Paragraph2.expected f = .negated ↔
      (f.supportsEstablishmentOfRuralRevitalizationFundsInMarketOrientedManner = .negated ∨
        f.focusesSupportOnRuralIndustryDevelopmentAndPublicInfrastructureConstruction = .negated) := by
  unfold art62Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art62_paragraph2_edges :
    art62Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art62Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art62Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art62Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 优化乡村营商环境。 -/
  optimizesRuralBusinessEnvironment : FactStatus
  /-- 鼓励创新投融资方式。 -/
  encouragesInnovativeInvestmentAndFinancingMethods : FactStatus
  /-- 引导社会资本投向乡村。 -/
  guidesSocialCapitalToRuralAreas : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 62 "3"
       "县级以上地方人民政府应当优化乡村营商环境，鼓励创新投融资方式，引导社会资本投向乡村。"
     methods := [.literal]
     conclusion := "第62条第3款三项任务全部成立的，第3款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第62条第3款三项任务：乡村营商环境、创新投融资方式及引导社会资本投向乡村的认定由外部事实或有权解释核定；县级以上地方人民政府为责任主体，不另作主体类型门控。"
     externalFacts := ["是否优化乡村营商环境", "是否鼓励创新投融资方式", "是否引导社会资本投向乡村"] },
   fun f =>
     (f.optimizesRuralBusinessEnvironment.and
        f.encouragesInnovativeInvestmentAndFinancingMethods).and
        f.guidesSocialCapitalToRuralAreas⟩

theorem art62_paragraph3_iff (f : Paragraph3Facts) :
    art62Paragraph3.expected f = .established ↔
      (f.optimizesRuralBusinessEnvironment = .established ∧
        f.encouragesInnovativeInvestmentAndFinancingMethods = .established ∧
        f.guidesSocialCapitalToRuralAreas = .established) := by
  unfold art62Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art62_paragraph3_negated_iff (f : Paragraph3Facts) :
    art62Paragraph3.expected f = .negated ↔
      (f.optimizesRuralBusinessEnvironment = .negated ∨
        f.encouragesInnovativeInvestmentAndFinancingMethods = .negated ∨
        f.guidesSocialCapitalToRuralAreas = .negated) := by
  unfold art62Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art62_paragraph3_edges :
    art62Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art62Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art62Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art62Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art62Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art62Paragraph1.reading.source.provision.article.base,
        art62Paragraph1.reading.source.provision.paragraph),
     (art62Paragraph2.reading.source.provision.article.base,
        art62Paragraph2.reading.source.provision.paragraph),
     (art62Paragraph3.reading.source.provision.article.base,
        art62Paragraph3.reading.source.provision.paragraph)] =
      [(62, "1"), (62, "2"), (62, "3")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport
