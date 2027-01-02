import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十七条：检验和检验鉴定业务的收费

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第三十七条：

商检机构和其他检验机构依照本法的规定实施检验和办理检验鉴定业务，依照国家有关规定收取费用。

本模块核验第37条：商检机构和其他检验机构依照本法规定实施检验和办理检验鉴定业务 ∧ 依照国家有关规定收取费用 → 第37条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection

open CnLaw CnLaw.Organization

@[legal_model] structure FeeCollectionFacts where
  /-- 商检机构和其他检验机构依照本法的规定实施检验和办理检验鉴定业务。 -/
  conductsInspectionAndAppraisalPerThisLaw : FactStatus
  /-- 依照国家有关规定收取费用。 -/
  chargesFeesPerRelevantStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37FeeCollection :
    LegalModel (FeeCollectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 37 "1"
       "商检机构和其他检验机构依照本法的规定实施检验和办理检验鉴定业务，依照国家有关规定收取费用。"
     methods := [.literal]
     conclusion := "商检机构和其他检验机构依照本法规定实施检验和办理检验鉴定业务 ∧ 依照国家有关规定收取费用的，第37条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第37条两要件：商检机构和其他检验机构依本法实施检验鉴定业务及依照国家有关规定收费的认定由外部事实或有权解释核定。"
     externalFacts := ["商检机构和其他检验机构是否依照本法的规定实施检验和办理检验鉴定业务，是否依照国家有关规定收取费用。"] },
   fun f =>
     f.conductsInspectionAndAppraisalPerThisLaw.and
       f.chargesFeesPerRelevantStateRegulations⟩

theorem art37_fee_collection_iff (f : FeeCollectionFacts) :
    art37FeeCollection.expected f = .established ↔
      (f.conductsInspectionAndAppraisalPerThisLaw = .established ∧
        f.chargesFeesPerRelevantStateRegulations = .established) := by
  unfold art37FeeCollection
  simp only [FactStatus.and_eq_established_iff]

theorem art37_fee_collection_negated_iff (f : FeeCollectionFacts) :
    art37FeeCollection.expected f = .negated ↔
      (f.conductsInspectionAndAppraisalPerThisLaw = .negated ∨
        f.chargesFeesPerRelevantStateRegulations = .negated) := by
  unfold art37FeeCollection
  simp only [FactStatus.and_eq_negated_iff]

theorem art37_fee_collection_edges :
    art37FeeCollection.expected ⟨.established, .established⟩ = .established ∧
    art37FeeCollection.expected ⟨.negated, .established⟩ = .negated ∧
    art37FeeCollection.expected ⟨.established, .negated⟩ = .negated ∧
    art37FeeCollection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37FeeCollection.reading.source.provision.article.base,
        art37FeeCollection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(37, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection
