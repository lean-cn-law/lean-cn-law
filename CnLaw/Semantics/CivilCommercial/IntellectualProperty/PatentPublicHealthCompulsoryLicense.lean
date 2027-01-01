import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第五十五条：公共健康目的下的药品强制许可与出口

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第五十五条：

为了公共健康目的，对取得专利权的药品，国务院专利行政部门可以给予制造并将其出口到符合中华人民共和国参加的有关国际条约规定的国家或者地区的强制许可。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第55条：为公共健康目的且针对取得专利权的药品，国务院专利行政部门可以给予制造并出口到符合我国参加的有关国际条约规定国家或地区的强制许可。
本模块不认定立法缺陷；公共健康目的、取得专利权药品及符合国际条约国家或地区的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense

open CnLaw CnLaw.Organization

@[legal_model] structure Art55Facts where
  /-- 为了公共健康目的。 -/
  forPublicHealthPurpose : FactStatus
  /-- 对取得专利权的药品。 -/
  drugHasObtainedPatentRight : FactStatus
  /-- 国务院专利行政部门可以给予制造并出口到符合国际条约规定国家或地区的强制许可。 -/
  mayGrantCompulsoryLicenseForManufactureAndExportToCompliantCountriesOrRegions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55 :
    LegalModel (Art55Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 55 "1"
       "为了公共健康目的，对取得专利权的药品，国务院专利行政部门可以给予制造并将其出口到符合中华人民共和国参加的有关国际条约规定的国家或者地区的强制许可。"
     methods := [.literal]
     conclusion := "为公共健康目的 ∧ 针对取得专利权的药品时，国务院专利行政部门可以给予制造并出口至符合国际条约规定国家或地区的强制许可；前提不成立视为未触发。"
     scopeNote := "只核第55条公共健康药品强制许可条件与授权：“可以”为授权性规范；公共健康目的、专利药品及符合国际条约国家或地区的认定由外部事实或有权解释核定；国务院专利行政部门为授权主体，不另作主体类型门控。"
     externalFacts := ["是否为了公共健康目的", "是否对取得专利权的药品", "是否给予制造并出口到符合国际条约规定国家或地区的强制许可"] },
   fun f =>
     (f.forPublicHealthPurpose.and
        f.drugHasObtainedPatentRight).not.or
        f.mayGrantCompulsoryLicenseForManufactureAndExportToCompliantCountriesOrRegions⟩

theorem art55_iff (f : Art55Facts) :
    art55.expected f = .established ↔
      ((f.forPublicHealthPurpose = .negated ∨
          f.drugHasObtainedPatentRight = .negated) ∨
        f.mayGrantCompulsoryLicenseForManufactureAndExportToCompliantCountriesOrRegions = .established) := by
  unfold art55
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art55_negated_iff (f : Art55Facts) :
    art55.expected f = .negated ↔
      (f.forPublicHealthPurpose = .established ∧
        f.drugHasObtainedPatentRight = .established ∧
        f.mayGrantCompulsoryLicenseForManufactureAndExportToCompliantCountriesOrRegions = .negated) := by
  unfold art55
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art55_edges :
    art55.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art55.expected ⟨.established, .established, .established⟩ = .established ∧
    art55.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art55.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art55.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art55.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art55.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art55.reading.source.provision.article.base,
      art55.reading.source.provision.paragraph) = (55, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentPublicHealthCompulsoryLicense
