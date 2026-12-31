import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第二十条：吨税征收的补充适用

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第二十条：

吨税的征收，本法未作规定的，依照有关税收征收管理的法律、行政法规的规定执行。

本模块核验第20条：吨税的征收 ∧ 本法未作规定 ∧ 依照有关税收征收管理的法律、行政法规的规定执行 → 第20条要求成立。
征收事项与补充适用的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback

open CnLaw CnLaw.Organization

@[legal_model] structure TaxCollectionFallbackFacts where
  /-- 吨税的征收。 -/
  tonnageTaxCollection : FactStatus
  /-- 本法未作规定。 -/
  thisLawHasNoProvision : FactStatus
  /-- 依照有关税收征收管理的法律、行政法规的规定执行。 -/
  appliesTaxCollectionLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20TaxCollectionFallback :
    LegalModel (TaxCollectionFallbackFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_051", "2017-12-27"⟩ 20 "1"
       "吨税的征收，本法未作规定的，依照有关税收征收管理的法律、行政法规的规定执行。"
     methods := [.literal]
     conclusion := "吨税征收 ∧ 本法未作规定 ∧ 依照税收征收管理法律行政法规执行的，第20条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第20条三要件：征收事项、本法无规定与补充适用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否吨税的征收，是否本法未作规定，是否依照有关税收征收管理的法律、行政法规的规定执行。"] },
   fun f =>
     (f.tonnageTaxCollection.and
        f.thisLawHasNoProvision).and
        f.appliesTaxCollectionLawsAndRegulations⟩

theorem art20_tax_collection_fallback_iff (f : TaxCollectionFallbackFacts) :
    art20TaxCollectionFallback.expected f = .established ↔
      (f.tonnageTaxCollection = .established ∧
        f.thisLawHasNoProvision = .established ∧
        f.appliesTaxCollectionLawsAndRegulations = .established) := by
  unfold art20TaxCollectionFallback
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art20_tax_collection_fallback_negated_iff (f : TaxCollectionFallbackFacts) :
    art20TaxCollectionFallback.expected f = .negated ↔
      (f.tonnageTaxCollection = .negated ∨
        f.thisLawHasNoProvision = .negated ∨
        f.appliesTaxCollectionLawsAndRegulations = .negated) := by
  unfold art20TaxCollectionFallback
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art20_tax_collection_fallback_edges :
    art20TaxCollectionFallback.expected ⟨.established, .established, .established⟩ = .established ∧
    art20TaxCollectionFallback.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art20TaxCollectionFallback.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art20TaxCollectionFallback.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art20TaxCollectionFallback.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20TaxCollectionFallback.reading.source.provision.article.base,
        art20TaxCollectionFallback.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(20, "1")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback
