import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十五条：法定用语含义

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十五条：

本法下列用语的含义：

（一）污染当量，是指根据污染物或者污染排放活动对环境的有害程度以及处理的技术经济性，衡量不同污染物对环境污染的综合性指标或者计量单位。同一介质相同污染当量的不同污染物，其污染程度基本相当。

（二）排污系数，是指在正常技术经济和管理条件下，生产单位产品所应排放的污染物量的统计平均值。

（三）物料衡算，是指根据物质质量守恒原理对生产过程中使用的原料、生产的产品和产生的废物等进行测算的一种方法。

本模块核验第25条三项用语定义及污染当量等效性表述四项内容。
本模块不认定立法缺陷；定义在具体个案中的适用与量化，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions

open CnLaw CnLaw.Organization

@[legal_model] structure Art25Facts where
  /-- 污染当量是根据环境有害程度和处理技术经济性衡量不同污染物环境污染的综合性指标或计量单位。 -/
  pollutionEquivalentIsComprehensiveIndicatorOrUnitMeasuringPollutionBasedOnHarmfulnessAndTechnicalEconomicTreatment : FactStatus
  /-- 同一介质相同污染当量的不同污染物污染程度基本相当。 -/
  differentPollutantsWithSamePollutionEquivalentInSameMediumHaveBasicallyEquivalentPollutionDegree : FactStatus
  /-- 排污系数是正常条件下生产单位产品应排放污染物量的统计平均值。 -/
  dischargeCoefficientIsStatisticalAverageOfPollutantsDischargedPerUnitProductUnderNormalConditions : FactStatus
  /-- 物料衡算基于质量守恒测算原料、产品和产生的废物等。 -/
  materialBalanceIsMethodMeasuringRawMaterialsProductsAndWasteBasedOnMassConservation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25 :
    LegalModel (Art25Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 25 "1"
       "本法下列用语的含义：\n（一）污染当量，是指根据污染物或者污染排放活动对环境的有害程度以及处理的技术经济性，衡量不同污染物对环境污染的综合性指标或者计量单位。同一介质相同污染当量的不同污染物，其污染程度基本相当。\n（二）排污系数，是指在正常技术经济和管理条件下，生产单位产品所应排放的污染物量的统计平均值。\n（三）物料衡算，是指根据物质质量守恒原理对生产过程中使用的原料、生产的产品和产生的废物等进行测算的一种方法。"
     methods := [.literal]
     conclusion := "第25条三项用语定义及污染当量等效性四项内容均成立的，第25条定义要求成立；任一项不成立的不成立。"
     scopeNote := "只核第25条各项法定用语含义：“环境有害程度”“技术经济性”“正常技术经济和管理条件”“物质质量守恒”等判断在具体个案中的适用由外部事实或有权解释核定。"
     externalFacts := ["污染当量定义是否成立", "同一介质相同污染当量不同污染物污染程度是否基本相当", "排污系数定义是否成立", "物料衡算定义是否成立"] },
   fun f =>
     (f.pollutionEquivalentIsComprehensiveIndicatorOrUnitMeasuringPollutionBasedOnHarmfulnessAndTechnicalEconomicTreatment.and
        f.differentPollutantsWithSamePollutionEquivalentInSameMediumHaveBasicallyEquivalentPollutionDegree).and
        (f.dischargeCoefficientIsStatisticalAverageOfPollutantsDischargedPerUnitProductUnderNormalConditions.and
          f.materialBalanceIsMethodMeasuringRawMaterialsProductsAndWasteBasedOnMassConservation)⟩

theorem art25_iff (f : Art25Facts) :
    art25.expected f = .established ↔
      (f.pollutionEquivalentIsComprehensiveIndicatorOrUnitMeasuringPollutionBasedOnHarmfulnessAndTechnicalEconomicTreatment = .established ∧
        f.differentPollutantsWithSamePollutionEquivalentInSameMediumHaveBasicallyEquivalentPollutionDegree = .established ∧
        f.dischargeCoefficientIsStatisticalAverageOfPollutantsDischargedPerUnitProductUnderNormalConditions = .established ∧
        f.materialBalanceIsMethodMeasuringRawMaterialsProductsAndWasteBasedOnMassConservation = .established) := by
  unfold art25
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_negated_iff (f : Art25Facts) :
    art25.expected f = .negated ↔
      (f.pollutionEquivalentIsComprehensiveIndicatorOrUnitMeasuringPollutionBasedOnHarmfulnessAndTechnicalEconomicTreatment = .negated ∨
        f.differentPollutantsWithSamePollutionEquivalentInSameMediumHaveBasicallyEquivalentPollutionDegree = .negated ∨
        f.dischargeCoefficientIsStatisticalAverageOfPollutantsDischargedPerUnitProductUnderNormalConditions = .negated ∨
        f.materialBalanceIsMethodMeasuringRawMaterialsProductsAndWasteBasedOnMassConservation = .negated) := by
  unfold art25
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_edges :
    art25.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art25.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art25.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art25.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art25.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art25.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art25.reading.source.provision.article.base,
      art25.reading.source.provision.paragraph) = (25, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDefinitions
