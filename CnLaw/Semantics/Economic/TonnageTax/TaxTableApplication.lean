import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第二条：吨税税目、税率依照附表执行

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第二条：

吨税的税目、税率依照本法所附的《吨税税目税率表》执行。

本模块核验第2条：吨税的税目 ∧ 税率 ∧ 依照本法所附《吨税税目税率表》执行 → 第2条要求成立。
税目税率表内容的具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication

open CnLaw CnLaw.Organization

@[legal_model] structure TaxTableApplicationFacts where
  /-- 吨税的税目。 -/
  tonnageTaxItems : FactStatus
  /-- 吨税的税率。 -/
  tonnageTaxRates : FactStatus
  /-- 依照本法所附《吨税税目税率表》执行。 -/
  appliedPerAttachedTable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2TaxTableApplication :
    LegalModel (TaxTableApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_051", "2017-12-27"⟩ 2 "1"
       "吨税的税目、税率依照本法所附的《吨税税目税率表》执行。"
     methods := [.literal]
     conclusion := "吨税的税目 ∧ 税率 ∧ 依照本法所附《吨税税目税率表》执行的，第2条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第2条三要件：税目、税率与附表适用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否吨税的税目，是否吨税的税率，是否依照本法所附《吨税税目税率表》执行。"] },
   fun f =>
     (f.tonnageTaxItems.and
        f.tonnageTaxRates).and
        f.appliedPerAttachedTable⟩

theorem art2_tax_table_application_iff (f : TaxTableApplicationFacts) :
    art2TaxTableApplication.expected f = .established ↔
      (f.tonnageTaxItems = .established ∧
        f.tonnageTaxRates = .established ∧
        f.appliedPerAttachedTable = .established) := by
  unfold art2TaxTableApplication
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_tax_table_application_negated_iff (f : TaxTableApplicationFacts) :
    art2TaxTableApplication.expected f = .negated ↔
      (f.tonnageTaxItems = .negated ∨
        f.tonnageTaxRates = .negated ∨
        f.appliedPerAttachedTable = .negated) := by
  unfold art2TaxTableApplication
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_tax_table_application_edges :
    art2TaxTableApplication.expected ⟨.established, .established, .established⟩ = .established ∧
    art2TaxTableApplication.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art2TaxTableApplication.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art2TaxTableApplication.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art2TaxTableApplication.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2TaxTableApplication.reading.source.provision.article.base,
        art2TaxTableApplication.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication
