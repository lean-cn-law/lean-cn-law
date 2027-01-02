import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第十一条：应纳税额计算方法

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第十一条：

环境保护税应纳税额按照下列方法计算：

（一）应税大气污染物的应纳税额为污染当量数乘以具体适用税额；

（二）应税水污染物的应纳税额为污染当量数乘以具体适用税额；

（三）应税固体废物的应纳税额为固体废物排放量乘以具体适用税额；

（四）应税噪声的应纳税额为超过国家规定标准的分贝数对应的具体适用税额。

本模块核验第11条四类应税污染物应纳税额计算规则：前三类为计税依据乘以具体适用税额，噪声为超标分贝数对应的具体适用税额。
本模块不认定立法缺陷；污染当量数、排放量、超标分贝数及具体适用税额的数值认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable

open CnLaw CnLaw.Organization

@[legal_model] structure Art11Facts where
  /-- 应税大气污染物应纳税额为污染当量数乘以具体适用税额。 -/
  airTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount : FactStatus
  /-- 应税水污染物应纳税额为污染当量数乘以具体适用税额。 -/
  waterTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount : FactStatus
  /-- 应税固体废物应纳税额为固体废物排放量乘以具体适用税额。 -/
  solidWasteTaxPayableEqualsSolidWasteDischargeAmountTimesApplicableTaxAmount : FactStatus
  /-- 应税噪声应纳税额为超过国家规定标准的分贝数对应的具体适用税额。 -/
  noiseTaxPayableEqualsApplicableTaxAmountCorrespondingToExcessDecibels : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11 :
    LegalModel (Art11Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 11 "1"
       "环境保护税应纳税额按照下列方法计算：\n（一）应税大气污染物的应纳税额为污染当量数乘以具体适用税额；\n（二）应税水污染物的应纳税额为污染当量数乘以具体适用税额；\n（三）应税固体废物的应纳税额为固体废物排放量乘以具体适用税额；\n（四）应税噪声的应纳税额为超过国家规定标准的分贝数对应的具体适用税额。"
     methods := [.literal]
     conclusion := "第11条四类应税污染物应纳税额计算规则均适用的，第11条要求成立；任一类不适用的不成立。"
     scopeNote := "只核第11条四类应纳税额计算规则：污染当量数、固体废物排放量、超标分贝数及具体适用税额的数值认定由外部事实或有权解释核定；具体数值计算依相应数据另核。"
     externalFacts := ["大气污染物应纳税额是否按污染当量数乘以具体适用税额计算", "水污染物应纳税额是否按污染当量数乘以具体适用税额计算", "固体废物应纳税额是否按固体废物排放量乘以具体适用税额计算", "噪声应纳税额是否按超过国家规定标准的分贝数对应的具体适用税额计算"] },
   fun f =>
     (f.airTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount.and
        f.waterTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount).and
        (f.solidWasteTaxPayableEqualsSolidWasteDischargeAmountTimesApplicableTaxAmount.and
          f.noiseTaxPayableEqualsApplicableTaxAmountCorrespondingToExcessDecibels)⟩

theorem art11_iff (f : Art11Facts) :
    art11.expected f = .established ↔
      (f.airTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount = .established ∧
        f.waterTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount = .established ∧
        f.solidWasteTaxPayableEqualsSolidWasteDischargeAmountTimesApplicableTaxAmount = .established ∧
        f.noiseTaxPayableEqualsApplicableTaxAmountCorrespondingToExcessDecibels = .established) := by
  unfold art11
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_negated_iff (f : Art11Facts) :
    art11.expected f = .negated ↔
      (f.airTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount = .negated ∨
        f.waterTaxPayableEqualsPollutionEquivalentQuantityTimesApplicableTaxAmount = .negated ∨
        f.solidWasteTaxPayableEqualsSolidWasteDischargeAmountTimesApplicableTaxAmount = .negated ∨
        f.noiseTaxPayableEqualsApplicableTaxAmountCorrespondingToExcessDecibels = .negated) := by
  unfold art11
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_edges :
    art11.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art11.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art11.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art11.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art11.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art11.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art11.reading.source.provision.article.base,
      art11.reading.source.provision.paragraph) = (11, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable
