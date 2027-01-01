import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十一条：核定计算情形下的税务机关核定

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十一条：

依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第21条：依照第10条第4项核定计算污染物排放量的，税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额三项后果均须成立。
本模块不认定立法缺陷；第10条第4项适用情形、核定结论及核定行为，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification

open CnLaw CnLaw.Organization

@[legal_model] structure Art21Facts where
  /-- 依照本法第十条第四项的规定核定计算污染物排放量。 -/
  calculatesPollutantEmissionAmountUnderArticle10Paragraph4 : FactStatus
  /-- 税务机关会同生态环境主管部门核定污染物排放种类。 -/
  determinesPollutantEmissionTypes : FactStatus
  /-- 税务机关会同生态环境主管部门核定污染物排放数量。 -/
  determinesPollutantEmissionQuantities : FactStatus
  /-- 税务机关会同生态环境主管部门核定应纳税额。 -/
  determinesPayableEnvironmentalTaxAmount : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21 :
    LegalModel (Art21Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 21 "1"
       "依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额。"
     methods := [.literal]
     conclusion := "依照第10条第4项核定计算污染物排放量的，税务机关会同生态环境主管部门核定种类 ∧ 数量 ∧ 应纳税额三项均须成立；条件不成立视为未触发。"
     scopeNote := "只核第21条核定情形：第10条第4项适用情形、核定污染物种类、数量及应纳税额的认定由外部事实或有权解释核定；核定主体为税务机关会同生态环境主管部门，不另作主体类型门控。"
     externalFacts := ["是否依照本法第十条第四项核定计算污染物排放量", "是否核定污染物排放种类", "是否核定污染物排放数量", "是否核定应纳税额"] },
   fun f =>
     f.calculatesPollutantEmissionAmountUnderArticle10Paragraph4.not.or
       (f.determinesPollutantEmissionTypes.and
         (f.determinesPollutantEmissionQuantities.and
           f.determinesPayableEnvironmentalTaxAmount))⟩

theorem art21_iff (f : Art21Facts) :
    art21.expected f = .established ↔
      (f.calculatesPollutantEmissionAmountUnderArticle10Paragraph4 = .negated ∨
        (f.determinesPollutantEmissionTypes = .established ∧
          f.determinesPollutantEmissionQuantities = .established ∧
          f.determinesPayableEnvironmentalTaxAmount = .established)) := by
  unfold art21
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art21_negated_iff (f : Art21Facts) :
    art21.expected f = .negated ↔
      (f.calculatesPollutantEmissionAmountUnderArticle10Paragraph4 = .established ∧
        (f.determinesPollutantEmissionTypes = .negated ∨
          f.determinesPollutantEmissionQuantities = .negated ∨
          f.determinesPayableEnvironmentalTaxAmount = .negated)) := by
  unfold art21
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art21_edges :
    art21.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art21.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art21.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art21.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art21.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art21.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art21.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art21.reading.source.provision.article.base,
      art21.reading.source.provision.paragraph) = (21, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification
