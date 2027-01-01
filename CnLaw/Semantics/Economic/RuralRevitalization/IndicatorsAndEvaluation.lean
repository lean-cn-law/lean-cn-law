import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十九条：指标统计体系与实施情况评估

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十九条：

国务院和省、自治区、直辖市人民政府有关部门建立客观反映乡村振兴进展的指标和统计体系。县级以上地方人民政府应当对本行政区域内乡村振兴战略实施情况进行评估。

本模块核验第69条三项并列要求：建立客观反映乡村振兴进展的指标体系、统计体系，以及县级以上地方人民政府对本行政区域实施情况进行评估。
本模块不认定立法缺陷；各项要求是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.IndicatorsAndEvaluation

open CnLaw CnLaw.Organization

@[legal_model] structure Art69Facts where
  /-- 建立客观反映乡村振兴进展的指标体系。 -/
  establishesIndicatorSystemObjectivelyReflectingRuralRevitalizationProgress : FactStatus
  /-- 建立客观反映乡村振兴进展的统计体系。 -/
  establishesStatisticalSystemObjectivelyReflectingRuralRevitalizationProgress : FactStatus
  /-- 县级以上地方人民政府对本行政区域内乡村振兴战略实施情况进行评估。 -/
  countyLevelAndAboveLocalGovernmentsEvaluateImplementationOfRuralRevitalizationStrategyWithinTheirJurisdiction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art69 :
    LegalModel (Art69Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 69 "1"
       "国务院和省、自治区、直辖市人民政府有关部门建立客观反映乡村振兴进展的指标和统计体系。县级以上地方人民政府应当对本行政区域内乡村振兴战略实施情况进行评估。"
     methods := [.literal]
     conclusion := "第69条三项要求全部成立的，第69条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第69条三项要求：指标和统计体系是否“客观反映乡村振兴进展”及评估结论的认定由外部事实或有权解释核定；国务院和省级有关部门、县级以上地方人民政府为责任主体，不另作主体类型门控。"
     externalFacts := ["是否建立客观反映乡村振兴进展的指标体系", "是否建立客观反映乡村振兴进展的统计体系", "县级以上地方人民政府是否对本行政区域内乡村振兴战略实施情况进行评估"] },
   fun f =>
     (f.establishesIndicatorSystemObjectivelyReflectingRuralRevitalizationProgress.and
        f.establishesStatisticalSystemObjectivelyReflectingRuralRevitalizationProgress).and
        f.countyLevelAndAboveLocalGovernmentsEvaluateImplementationOfRuralRevitalizationStrategyWithinTheirJurisdiction⟩

theorem art69_iff (f : Art69Facts) :
    art69.expected f = .established ↔
      (f.establishesIndicatorSystemObjectivelyReflectingRuralRevitalizationProgress = .established ∧
        f.establishesStatisticalSystemObjectivelyReflectingRuralRevitalizationProgress = .established ∧
        f.countyLevelAndAboveLocalGovernmentsEvaluateImplementationOfRuralRevitalizationStrategyWithinTheirJurisdiction = .established) := by
  unfold art69
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art69_negated_iff (f : Art69Facts) :
    art69.expected f = .negated ↔
      (f.establishesIndicatorSystemObjectivelyReflectingRuralRevitalizationProgress = .negated ∨
        f.establishesStatisticalSystemObjectivelyReflectingRuralRevitalizationProgress = .negated ∨
        f.countyLevelAndAboveLocalGovernmentsEvaluateImplementationOfRuralRevitalizationStrategyWithinTheirJurisdiction = .negated) := by
  unfold art69
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art69_edges :
    art69.expected ⟨.established, .established, .established⟩ = .established ∧
    art69.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art69.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art69.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art69.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art69.reading.source.provision.article.base,
      art69.reading.source.provision.paragraph) = (69, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.IndicatorsAndEvaluation
