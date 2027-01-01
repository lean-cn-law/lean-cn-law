import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第七条：计税依据

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第七条：

应税污染物的计税依据，按照下列方法确定：

（一）应税大气污染物按照污染物排放量折合的污染当量数确定；

（二）应税水污染物按照污染物排放量折合的污染当量数确定；

（三）应税固体废物按照固体废物的排放量确定；

（四）应税噪声按照超过国家规定标准的分贝数确定。

本模块核验第7条四类应税污染物计税依据的确定方法。
本模块不认定立法缺陷；排放量、污染当量数及超标分贝数的具体计算，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis

open CnLaw CnLaw.Organization

@[legal_model] structure Art7Facts where
  /-- 应税大气污染物按照污染物排放量折合的污染当量数确定计税依据。 -/
  airPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount : FactStatus
  /-- 应税水污染物按照污染物排放量折合的污染当量数确定计税依据。 -/
  waterPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount : FactStatus
  /-- 应税固体废物按照固体废物的排放量确定计税依据。 -/
  solidWasteTaxBasisDeterminedBySolidWasteDischargeAmount : FactStatus
  /-- 应税噪声按照超过国家规定标准的分贝数确定计税依据。 -/
  noiseTaxBasisDeterminedByDecibelLevelExceedingNationalStandard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7 :
    LegalModel (Art7Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 7 "1"
       "应税污染物的计税依据，按照下列方法确定：\n（一）应税大气污染物按照污染物排放量折合的污染当量数确定；\n（二）应税水污染物按照污染物排放量折合的污染当量数确定；\n（三）应税固体废物按照固体废物的排放量确定；\n（四）应税噪声按照超过国家规定标准的分贝数确定。"
     methods := [.literal]
     conclusion := "第7条四类应税污染物计税依据确定方法均满足的，第7条要求成立；任一类不成立的不成立。"
     scopeNote := "只核第7条四类计税依据的确定方法：污染物排放量、污染当量数、固体废物排放量及超过国家规定标准分贝数的具体认定和计算由外部事实或有权解释核定。"
     externalFacts := ["大气污染物计税依据是否按照排放量折合的污染当量数确定", "水污染物计税依据是否按照排放量折合的污染当量数确定", "固体废物计税依据是否按照固体废物排放量确定", "噪声计税依据是否按照超过国家规定标准的分贝数确定"] },
   fun f =>
     (f.airPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount.and
        f.waterPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount).and
        (f.solidWasteTaxBasisDeterminedBySolidWasteDischargeAmount.and
          f.noiseTaxBasisDeterminedByDecibelLevelExceedingNationalStandard)⟩

theorem art7_iff (f : Art7Facts) :
    art7.expected f = .established ↔
      (f.airPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount = .established ∧
        f.waterPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount = .established ∧
        f.solidWasteTaxBasisDeterminedBySolidWasteDischargeAmount = .established ∧
        f.noiseTaxBasisDeterminedByDecibelLevelExceedingNationalStandard = .established) := by
  unfold art7
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_negated_iff (f : Art7Facts) :
    art7.expected f = .negated ↔
      (f.airPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount = .negated ∨
        f.waterPollutantTaxBasisDeterminedByPollutionEquivalentQuantityConvertedFromEmissionAmount = .negated ∨
        f.solidWasteTaxBasisDeterminedBySolidWasteDischargeAmount = .negated ∨
        f.noiseTaxBasisDeterminedByDecibelLevelExceedingNationalStandard = .negated) := by
  unfold art7
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_edges :
    art7.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art7.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art7.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art7.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art7.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art7.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art7.reading.source.provision.article.base,
      art7.reading.source.provision.paragraph) = (7, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis
