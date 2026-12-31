import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百二十六条：托运人提供资料文件的义务与责任

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百二十六条：

托运人应当提供必需的资料和文件，以便在货物交付收货人前完成法律、行政法规规定的有关手续；因没有此种资料、文件，或者此种资料、文件不充足或者不符合规定造成的损失，除由于承运人或者其受雇人、代理人的过错造成的外，托运人应当对承运人承担责任。

除法律、行政法规另有规定外，承运人没有对前款规定的资料或者文件进行检查的义务。

本模块分款及分句核验第126条：
- 第1款第一句：托运人提供必需的资料和文件，以便在交付收货人前完成法定手续 → 第1款第一句要求成立。
- 第1款第二句：（资料文件没有 ∨ 不充足 ∨ 不符合规定）∧ 造成损失 ∧ 非由于承运人或者其受雇人、代理人的过错造成 → 托运人对承运人承担责任。
- 第2款：非法律、行政法规另有规定 ∧ 承运人没有对前款资料或者文件进行检查的义务 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 126, "1"⟩
  quotation := "托运人应当提供必需的资料和文件，以便在货物交付收货人前完成法律、行政法规规定的有关手续；因没有此种资料、文件，或者此种资料、文件不充足或者不符合规定造成的损失，除由于承运人或者其受雇人、代理人的过错造成的外，托运人应当对承运人承担责任。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 126, "2"⟩
  quotation := "除法律、行政法规另有规定外，承运人没有对前款规定的资料或者文件进行检查的义务。"

@[legal_model] structure ProvideMaterialsFacts where
  /-- 托运人提供必需的资料和文件，以便在货物交付收货人前完成法律、行政法规规定的有关手续。 -/
  consignorProvidesRequiredMaterialsForFormalities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126ProvideMaterials :
    LegalModel (ProvideMaterialsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "托运人提供必需的资料和文件以便在交付收货人前完成法律、行政法规规定手续的，第126条第1款第一句要求成立；否则不成立。"
     scopeNote := "只核第126条第1款第一句：必需资料文件的提供及交付前完成手续的认定由外部事实或有权解释核定。"
     externalFacts := ["托运人是否提供必需的资料和文件以便在货物交付收货人前完成法律、行政法规规定的有关手续。"] },
   fun f => f.consignorProvidesRequiredMaterialsForFormalities⟩

theorem art126_provide_materials_iff (f : ProvideMaterialsFacts) :
    art126ProvideMaterials.expected f = .established ↔
      f.consignorProvidesRequiredMaterialsForFormalities = .established := by
  unfold art126ProvideMaterials
  rfl

theorem art126_provide_materials_negated_iff (f : ProvideMaterialsFacts) :
    art126ProvideMaterials.expected f = .negated ↔
      f.consignorProvidesRequiredMaterialsForFormalities = .negated := by
  unfold art126ProvideMaterials
  rfl

theorem art126_provide_materials_edges :
    art126ProvideMaterials.expected ⟨.established⟩ = .established ∧
    art126ProvideMaterials.expected ⟨.negated⟩ = .negated ∧
    art126ProvideMaterials.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ConsignorDocumentsLiabilityFacts where
  /-- 没有此种资料、文件，或者此种资料、文件不充足或者不符合规定。 -/
  materialsMissingInadequateOrNonCompliant : FactStatus
  /-- 造成损失。 -/
  causesLoss : FactStatus
  /-- 损失由于承运人或者其受雇人、代理人的过错造成。 -/
  lossCausedByCarrierOrServantAgentFault : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126ConsignorDocumentsLiability :
    LegalModel (ConsignorDocumentsLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "（没有此种资料文件 ∨ 不充足 ∨ 不符合规定）∧ 造成损失 ∧ 非由于承运人或者其受雇人、代理人的过错造成的，托运人应当对承运人承担责任，第126条第1款第二句要求成立；否则不成立。"
     scopeNote := "只核第126条第1款第二句三要件：资料文件瑕疵、损失及承运人或其受雇人代理人过错的认定由外部事实或有权解释核定。"
     externalFacts := ["是否没有此种资料、文件或者不充足、不符合规定，是否造成损失，损失是否由于承运人或者其受雇人、代理人的过错造成。"] },
   fun f =>
     (f.materialsMissingInadequateOrNonCompliant.and f.causesLoss).and
       f.lossCausedByCarrierOrServantAgentFault.not⟩

theorem art126_consignor_documents_liability_iff (f : ConsignorDocumentsLiabilityFacts) :
    art126ConsignorDocumentsLiability.expected f = .established ↔
      (f.materialsMissingInadequateOrNonCompliant = .established ∧
        f.causesLoss = .established ∧
        f.lossCausedByCarrierOrServantAgentFault = .negated) := by
  unfold art126ConsignorDocumentsLiability
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art126_consignor_documents_liability_negated_iff (f : ConsignorDocumentsLiabilityFacts) :
    art126ConsignorDocumentsLiability.expected f = .negated ↔
      (f.materialsMissingInadequateOrNonCompliant = .negated ∨
        f.causesLoss = .negated ∨
        f.lossCausedByCarrierOrServantAgentFault = .established) := by
  unfold art126ConsignorDocumentsLiability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art126_consignor_documents_liability_edges :
    art126ConsignorDocumentsLiability.expected ⟨.established, .established, .negated⟩ = .established ∧
    art126ConsignorDocumentsLiability.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art126ConsignorDocumentsLiability.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art126ConsignorDocumentsLiability.expected ⟨.established, .established, .established⟩ = .negated ∧
    art126ConsignorDocumentsLiability.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierInspectionDutyFacts where
  /-- 法律、行政法规另有规定。 -/
  lawsOrAdministrativeRegulationsProvideOtherwise : FactStatus
  /-- 承运人没有对前款规定的资料或者文件进行检查的义务。 -/
  carrierHasNoInspectionDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art126CarrierInspectionDuty :
    LegalModel (CarrierInspectionDutyFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "非法律、行政法规另有规定 ∧ 承运人没有对前款规定的资料或者文件进行检查的义务的，第126条第2款要求成立；否则不成立。"
     scopeNote := "只核第126条第2款两要件：法律行政法规另有规定及承运人检查义务的认定由外部事实或有权解释核定。"
     externalFacts := ["法律、行政法规是否另有规定，承运人是否没有对前款规定的资料或者文件进行检查的义务。"] },
   fun f =>
     f.lawsOrAdministrativeRegulationsProvideOtherwise.not.and
       f.carrierHasNoInspectionDuty⟩

theorem art126_carrier_inspection_duty_iff (f : CarrierInspectionDutyFacts) :
    art126CarrierInspectionDuty.expected f = .established ↔
      (f.lawsOrAdministrativeRegulationsProvideOtherwise = .negated ∧
        f.carrierHasNoInspectionDuty = .established) := by
  unfold art126CarrierInspectionDuty
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art126_carrier_inspection_duty_negated_iff (f : CarrierInspectionDutyFacts) :
    art126CarrierInspectionDuty.expected f = .negated ↔
      (f.lawsOrAdministrativeRegulationsProvideOtherwise = .established ∨
        f.carrierHasNoInspectionDuty = .negated) := by
  unfold art126CarrierInspectionDuty
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art126_carrier_inspection_duty_edges :
    art126CarrierInspectionDuty.expected ⟨.negated, .established⟩ = .established ∧
    art126CarrierInspectionDuty.expected ⟨.established, .established⟩ = .negated ∧
    art126CarrierInspectionDuty.expected ⟨.negated, .negated⟩ = .negated ∧
    art126CarrierInspectionDuty.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art126ProvideMaterials.reading.source.provision.article.base,
        art126ProvideMaterials.reading.source.provision.paragraph),
     (art126ConsignorDocumentsLiability.reading.source.provision.article.base,
        art126ConsignorDocumentsLiability.reading.source.provision.paragraph),
     (art126CarrierInspectionDuty.reading.source.provision.article.base,
        art126CarrierInspectionDuty.reading.source.provision.paragraph)] =
      [(126, "1"), (126, "1"), (126, "2")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability
