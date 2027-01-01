import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第八条：污染当量数计算与当量值附表

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第八条：

应税大气污染物、水污染物的污染当量数，以该污染物的排放量除以该污染物的污染当量值计算。每种应税大气污染物、水污染物的具体污染当量值，依照本法所附《应税污染物和当量值表》执行。

本模块核验第8条三项要求：大气污染物污染当量数按排放量除以当量值计算、水污染物污染当量数按排放量除以当量值计算、具体当量值依照所附《应税污染物和当量值表》执行。
本模块不认定立法缺陷；排放量、当量值及计算结果，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue

open CnLaw CnLaw.Organization

@[legal_model] structure Art8Facts where
  /-- 应税大气污染物污染当量数按排放量除以污染当量值计算。 -/
  airPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue : FactStatus
  /-- 应税水污染物污染当量数按排放量除以污染当量值计算。 -/
  waterPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue : FactStatus
  /-- 具体污染当量值依照所附《应税污染物和当量值表》执行。 -/
  specificPollutionEquivalentValuesImplementedAccordingToAttachedTable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8 :
    LegalModel (Art8Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 8 "1"
       "应税大气污染物、水污染物的污染当量数，以该污染物的排放量除以该污染物的污染当量值计算。每种应税大气污染物、水污染物的具体污染当量值，依照本法所附《应税污染物和当量值表》执行。"
     methods := [.literal]
     conclusion := "第8条三项要求全部成立的，第8条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第8条污染当量数计算方法与当量值附表依据：排放量、污染当量值、具体计算结果及附表条目的认定由外部事实或有权解释核定；本模块不进行数值运算转录。"
     externalFacts := ["大气污染物污染当量数是否按排放量除以污染当量值计算", "水污染物污染当量数是否按排放量除以污染当量值计算", "具体污染当量值是否依照所附《应税污染物和当量值表》执行"] },
   fun f =>
     (f.airPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue.and
        f.waterPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue).and
        f.specificPollutionEquivalentValuesImplementedAccordingToAttachedTable⟩

theorem art8_iff (f : Art8Facts) :
    art8.expected f = .established ↔
      (f.airPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue = .established ∧
        f.waterPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue = .established ∧
        f.specificPollutionEquivalentValuesImplementedAccordingToAttachedTable = .established) := by
  unfold art8
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art8_negated_iff (f : Art8Facts) :
    art8.expected f = .negated ↔
      (f.airPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue = .negated ∨
        f.waterPollutantEquivalentQuantityCalculatedByDividingEmissionAmountByEquivalentValue = .negated ∨
        f.specificPollutionEquivalentValuesImplementedAccordingToAttachedTable = .negated) := by
  unfold art8
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art8_edges :
    art8.expected ⟨.established, .established, .established⟩ = .established ∧
    art8.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art8.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art8.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art8.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art8.reading.source.provision.article.base,
      art8.reading.source.provision.paragraph) = (8, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue
