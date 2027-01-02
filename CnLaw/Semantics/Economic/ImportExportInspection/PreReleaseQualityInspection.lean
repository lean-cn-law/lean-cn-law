import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第二十条：列入目录出口商品的出厂前质量监督管理和检验

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第二十条：

商检机构根据便利对外贸易的需要，可以按照国家规定对列入目录的出口商品进行出厂前的质量监督管理和检验。

本模块核验第20条：属于列入目录的出口商品 → 商检机构根据便利对外贸易需要可以按照国家规定进行出厂前质量监督管理和检验（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection

open CnLaw CnLaw.Organization

@[legal_model] structure PreReleaseQualityInspectionFacts where
  /-- 属于列入目录的出口商品。 -/
  listedExportCommodity : FactStatus
  /-- 商检机构根据便利对外贸易需要，可以按照国家规定对列入目录的出口商品进行出厂前的质量监督管理和检验。 -/
  mayConductPreReleaseQualitySupervisionAndInspectionPerStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20PreReleaseQualityInspection :
    LegalModel (PreReleaseQualityInspectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 20 "1"
       "商检机构根据便利对外贸易的需要，可以按照国家规定对列入目录的出口商品进行出厂前的质量监督管理和检验。"
     methods := [.literal]
     conclusion := "不属列入目录出口商品 ∨ 商检机构根据便利对外贸易需要可以按照国家规定进行出厂前质量监督管理和检验的，第20条要求成立；属列入目录商品而不得进行的则不成立。"
     scopeNote := "只核第20条条件式：列入目录出口商品、便利对外贸易需要及出厂前质量监督管理检验的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否属于列入目录的出口商品，商检机构是否根据便利对外贸易的需要，按照国家规定可以对该出口商品进行出厂前的质量监督管理和检验。"] },
   fun f =>
     f.listedExportCommodity.not.or
       f.mayConductPreReleaseQualitySupervisionAndInspectionPerStateRegulations⟩

theorem art20_pre_release_quality_inspection_iff (f : PreReleaseQualityInspectionFacts) :
    art20PreReleaseQualityInspection.expected f = .established ↔
      (f.listedExportCommodity = .negated ∨
        f.mayConductPreReleaseQualitySupervisionAndInspectionPerStateRegulations = .established) := by
  unfold art20PreReleaseQualityInspection
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art20_pre_release_quality_inspection_negated_iff (f : PreReleaseQualityInspectionFacts) :
    art20PreReleaseQualityInspection.expected f = .negated ↔
      (f.listedExportCommodity = .established ∧
        f.mayConductPreReleaseQualitySupervisionAndInspectionPerStateRegulations = .negated) := by
  unfold art20PreReleaseQualityInspection
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art20_pre_release_quality_inspection_edges :
    art20PreReleaseQualityInspection.expected ⟨.negated, .negated⟩ = .established ∧
    art20PreReleaseQualityInspection.expected ⟨.established, .established⟩ = .established ∧
    art20PreReleaseQualityInspection.expected ⟨.established, .negated⟩ = .negated ∧
    art20PreReleaseQualityInspection.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20PreReleaseQualityInspection.reading.source.provision.article.base,
        art20PreReleaseQualityInspection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(20, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection
