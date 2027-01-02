import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第七条：目录商品检验依据、强制性要求制定与国外标准参照

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第七条：

列入目录的进出口商品，按照国家技术规范的强制性要求进行检验；尚未制定国家技术规范的强制性要求的，应当依法及时制定，未制定之前，可以参照国家商检部门指定的国外有关标准进行检验。

本模块核验第7条：
- 列入目录商品按国家技术规范强制性要求检验 → 检验依据要求成立。
- 尚未制定强制性要求 → 应当依法及时制定（条件式）。
- 尚未制定之前 → 可以参照国家商检部门指定的国外有关标准检验（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference

open CnLaw CnLaw.Organization

@[legal_model] structure InspectionBasisFacts where
  /-- 列入目录的进出口商品按照国家技术规范的强制性要求进行检验。 -/
  listedCommoditiesInspectedPerMandatoryNationalTechnicalRequirements : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7InspectionBasis :
    LegalModel (InspectionBasisFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 7 "1"
       "列入目录的进出口商品，按照国家技术规范的强制性要求进行检验；尚未制定国家技术规范的强制性要求的，应当依法及时制定，未制定之前，可以参照国家商检部门指定的国外有关标准进行检验。"
     methods := [.literal]
     conclusion := "列入目录商品按国家技术规范强制性要求检验的，第7条第一句要求成立；否则不成立。"
     scopeNote := "只核第7条第一句检验依据：列入目录商品、国家技术规范强制性要求及检验的认定由外部事实或有权解释核定。"
     externalFacts := ["列入目录的进出口商品是否按照国家技术规范的强制性要求进行检验。"] },
   fun f => f.listedCommoditiesInspectedPerMandatoryNationalTechnicalRequirements⟩

theorem art7_inspection_basis_iff (f : InspectionBasisFacts) :
    art7InspectionBasis.expected f = .established ↔
      f.listedCommoditiesInspectedPerMandatoryNationalTechnicalRequirements = .established := by
  unfold art7InspectionBasis
  rfl

theorem art7_inspection_basis_negated_iff (f : InspectionBasisFacts) :
    art7InspectionBasis.expected f = .negated ↔
      f.listedCommoditiesInspectedPerMandatoryNationalTechnicalRequirements = .negated := by
  unfold art7InspectionBasis
  rfl

theorem art7_inspection_basis_edges :
    art7InspectionBasis.expected ⟨.established⟩ = .established ∧
    art7InspectionBasis.expected ⟨.negated⟩ = .negated ∧
    art7InspectionBasis.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure TimelyFormulationFacts where
  /-- 尚未制定国家技术规范的强制性要求。 -/
  mandatoryTechnicalRequirementsNotYetFormulated : FactStatus
  /-- 依法及时制定。 -/
  formulatedTimelyAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7TimelyFormulation :
    LegalModel (TimelyFormulationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 7 "1"
       "列入目录的进出口商品，按照国家技术规范的强制性要求进行检验；尚未制定国家技术规范的强制性要求的，应当依法及时制定，未制定之前，可以参照国家商检部门指定的国外有关标准进行检验。"
     methods := [.literal]
     conclusion := "已制定强制性要求 ∨ 尚未制定时依法及时制定的，第7条第二句要求成立；尚未制定而未依法及时制定的不成立。"
     scopeNote := "只核第7条第二句条件式：尚未制定与依法及时制定的认定由外部事实或有权解释核定。"
     externalFacts := ["国家技术规范的强制性要求是否尚未制定，是否依法及时制定。"] },
   fun f =>
     f.mandatoryTechnicalRequirementsNotYetFormulated.not.or
       f.formulatedTimelyAccordingToLaw⟩

theorem art7_timely_formulation_iff (f : TimelyFormulationFacts) :
    art7TimelyFormulation.expected f = .established ↔
      (f.mandatoryTechnicalRequirementsNotYetFormulated = .negated ∨
        f.formulatedTimelyAccordingToLaw = .established) := by
  unfold art7TimelyFormulation
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art7_timely_formulation_negated_iff (f : TimelyFormulationFacts) :
    art7TimelyFormulation.expected f = .negated ↔
      (f.mandatoryTechnicalRequirementsNotYetFormulated = .established ∧
        f.formulatedTimelyAccordingToLaw = .negated) := by
  unfold art7TimelyFormulation
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art7_timely_formulation_edges :
    art7TimelyFormulation.expected ⟨.negated, .negated⟩ = .established ∧
    art7TimelyFormulation.expected ⟨.established, .established⟩ = .established ∧
    art7TimelyFormulation.expected ⟨.established, .negated⟩ = .negated ∧
    art7TimelyFormulation.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure ForeignStandardReferenceFacts where
  /-- 尚未制定国家技术规范的强制性要求之前。 -/
  beforeMandatoryTechnicalRequirementsFormulated : FactStatus
  /-- 可以参照国家商检部门指定的国外有关标准进行检验。 -/
  mayInspectByReferenceToDesignatedForeignStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7ForeignStandardReference :
    LegalModel (ForeignStandardReferenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 7 "1"
       "列入目录的进出口商品，按照国家技术规范的强制性要求进行检验；尚未制定国家技术规范的强制性要求的，应当依法及时制定，未制定之前，可以参照国家商检部门指定的国外有关标准进行检验。"
     methods := [.literal]
     conclusion := "已制定强制性要求 ∨ 未制定之前可以参照国家商检部门指定国外有关标准检验的，第7条第三句要求成立；未制定之前不得参照的不成立。"
     scopeNote := "只核第7条第三句条件式：未制定之前与国家商检部门指定国外标准的认定由外部事实或有权解释核定；“可以参照”为授权性规范。"
     externalFacts := ["国家技术规范的强制性要求是否尚未制定，未制定之前是否可以参照国家商检部门指定的国外有关标准进行检验。"] },
   fun f =>
     f.beforeMandatoryTechnicalRequirementsFormulated.not.or
       f.mayInspectByReferenceToDesignatedForeignStandards⟩

theorem art7_foreign_standard_reference_iff (f : ForeignStandardReferenceFacts) :
    art7ForeignStandardReference.expected f = .established ↔
      (f.beforeMandatoryTechnicalRequirementsFormulated = .negated ∨
        f.mayInspectByReferenceToDesignatedForeignStandards = .established) := by
  unfold art7ForeignStandardReference
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art7_foreign_standard_reference_negated_iff (f : ForeignStandardReferenceFacts) :
    art7ForeignStandardReference.expected f = .negated ↔
      (f.beforeMandatoryTechnicalRequirementsFormulated = .established ∧
        f.mayInspectByReferenceToDesignatedForeignStandards = .negated) := by
  unfold art7ForeignStandardReference
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art7_foreign_standard_reference_edges :
    art7ForeignStandardReference.expected ⟨.negated, .negated⟩ = .established ∧
    art7ForeignStandardReference.expected ⟨.established, .established⟩ = .established ∧
    art7ForeignStandardReference.expected ⟨.established, .negated⟩ = .negated ∧
    art7ForeignStandardReference.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7InspectionBasis.reading.source.provision.article.base,
        art7InspectionBasis.reading.source.provision.paragraph),
     (art7TimelyFormulation.reading.source.provision.article.base,
        art7TimelyFormulation.reading.source.provision.paragraph),
     (art7ForeignStandardReference.reading.source.provision.article.base,
        art7ForeignStandardReference.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "1"), (7, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference
