import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百二十二条：航空货运单的初步证据效力

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百二十二条：

航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。

航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力。除经过承运人和托运人当面查对并在航空货运单上注明经过查对或者书写关于货物的外表情况的说明外，航空货运单上关于货物的数量、体积和情况的说明不能构成不利于承运人的证据。

本模块分条核验第122条：
- 第1款：航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。
- 第2款第一句：航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力。
- 第2款第二句：数量、体积和情况的说明存在 ∧ 未（经过当面查对 ∧ 在航空货运单上注明经过查对或者书写外表情况说明）→ 不能构成不利于承运人的证据。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 122, "1"⟩
  quotation := "航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 122, "2"⟩
  quotation := "航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力。除经过承运人和托运人当面查对并在航空货运单上注明经过查对或者书写关于货物的外表情况的说明外，航空货运单上关于货物的数量、体积和情况的说明不能构成不利于承运人的证据。"

@[legal_model] structure AirWaybillPrimaFacieFacts where
  /-- 航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。 -/
  airWaybillIsPrimaFacieEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122AirWaybillPrimaFacie :
    LegalModel (AirWaybillPrimaFacieFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据的，第122条第1款要求成立；否则不成立。"
     scopeNote := "只核第122条第1款：航空货运单是否构成初步证据的认定由外部事实或有权解释核定。"
     externalFacts := ["航空货运单是否构成航空货物运输合同订立、运输条件及承运人接受货物的初步证据。"] },
   fun f => f.airWaybillIsPrimaFacieEvidence⟩

theorem art122_air_waybill_prima_facie_iff (f : AirWaybillPrimaFacieFacts) :
    art122AirWaybillPrimaFacie.expected f = .established ↔
      f.airWaybillIsPrimaFacieEvidence = .established := by
  unfold art122AirWaybillPrimaFacie
  rfl

theorem art122_air_waybill_prima_facie_negated_iff (f : AirWaybillPrimaFacieFacts) :
    art122AirWaybillPrimaFacie.expected f = .negated ↔
      f.airWaybillIsPrimaFacieEvidence = .negated := by
  unfold art122AirWaybillPrimaFacie
  rfl

theorem art122_air_waybill_prima_facie_edges :
    art122AirWaybillPrimaFacie.expected ⟨.established⟩ = .established ∧
    art122AirWaybillPrimaFacie.expected ⟨.negated⟩ = .negated ∧
    art122AirWaybillPrimaFacie.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure WeightPackingPrimaFacieFacts where
  /-- 航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力。 -/
  weightDimensionPackingCountHavePrimaFacieEffect : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122WeightPackingPrimaFacie :
    LegalModel (WeightPackingPrimaFacieFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "航空货运单上关于货物的重量、尺寸、包装和包装件数的说明具有初步证据的效力的，第122条第2款第一句要求成立；否则不成立。"
     scopeNote := "只核第122条第2款第一句：重量、尺寸、包装和包装件数说明是否具有初步证据效力的认定由外部事实或有权解释核定。"
     externalFacts := ["航空货运单上关于货物的重量、尺寸、包装和包装件数的说明是否具有初步证据的效力。"] },
   fun f => f.weightDimensionPackingCountHavePrimaFacieEffect⟩

theorem art122_weight_packing_prima_facie_iff (f : WeightPackingPrimaFacieFacts) :
    art122WeightPackingPrimaFacie.expected f = .established ↔
      f.weightDimensionPackingCountHavePrimaFacieEffect = .established := by
  unfold art122WeightPackingPrimaFacie
  rfl

theorem art122_weight_packing_prima_facie_negated_iff (f : WeightPackingPrimaFacieFacts) :
    art122WeightPackingPrimaFacie.expected f = .negated ↔
      f.weightDimensionPackingCountHavePrimaFacieEffect = .negated := by
  unfold art122WeightPackingPrimaFacie
  rfl

theorem art122_weight_packing_prima_facie_edges :
    art122WeightPackingPrimaFacie.expected ⟨.established⟩ = .established ∧
    art122WeightPackingPrimaFacie.expected ⟨.negated⟩ = .negated ∧
    art122WeightPackingPrimaFacie.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure QuantityVolumeConditionEvidenceFacts where
  /-- 航空货运单上关于货物的数量、体积和情况的说明存在。 -/
  quantityVolumeConditionStatementsPresent : FactStatus
  /-- 经过承运人和托运人当面查对。 -/
  checkedInPersonByCarrierAndConsignor : FactStatus
  /-- 在航空货运单上注明经过查对或者书写关于货物的外表情况的说明。 -/
  notedOnWaybillOrDescribedExternalCondition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122QuantityVolumeConditionEvidence :
    LegalModel (QuantityVolumeConditionEvidenceFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "数量、体积和情况的说明存在 ∧ 未（经过承运人和托运人当面查对 ∧ 在航空货运单上注明经过查对或者书写关于货物的外表情况的说明）的，不能构成不利于承运人的证据，第122条第2款第二句要求成立；否则不成立。"
     scopeNote := "只核第122条第2款第二句：说明存在、当面查对及注明或书写外表情况说明的认定由外部事实或有权解释核定。"
     externalFacts := ["航空货运单上关于货物的数量、体积和情况的说明是否存在，是否经过承运人和托运人当面查对，是否在航空货运单上注明经过查对或者书写关于货物的外表情况的说明。"] },
   fun f =>
     f.quantityVolumeConditionStatementsPresent.and
       (f.checkedInPersonByCarrierAndConsignor.and
         f.notedOnWaybillOrDescribedExternalCondition).not⟩

theorem art122_quantity_volume_condition_evidence_iff
    (f : QuantityVolumeConditionEvidenceFacts) :
    art122QuantityVolumeConditionEvidence.expected f = .established ↔
      (f.quantityVolumeConditionStatementsPresent = .established ∧
        (f.checkedInPersonByCarrierAndConsignor = .negated ∨
          f.notedOnWaybillOrDescribedExternalCondition = .negated)) := by
  unfold art122QuantityVolumeConditionEvidence
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art122_quantity_volume_condition_evidence_negated_iff
    (f : QuantityVolumeConditionEvidenceFacts) :
    art122QuantityVolumeConditionEvidence.expected f = .negated ↔
      (f.quantityVolumeConditionStatementsPresent = .negated ∨
        (f.checkedInPersonByCarrierAndConsignor = .established ∧
          f.notedOnWaybillOrDescribedExternalCondition = .established)) := by
  unfold art122QuantityVolumeConditionEvidence
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem art122_quantity_volume_condition_evidence_edges :
    art122QuantityVolumeConditionEvidence.expected ⟨.established, .negated, .established⟩ = .established ∧
    art122QuantityVolumeConditionEvidence.expected ⟨.established, .established, .negated⟩ = .established ∧
    art122QuantityVolumeConditionEvidence.expected ⟨.established, .established, .established⟩ = .negated ∧
    art122QuantityVolumeConditionEvidence.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art122QuantityVolumeConditionEvidence.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art122AirWaybillPrimaFacie.reading.source.provision.article.base,
        art122AirWaybillPrimaFacie.reading.source.provision.paragraph),
     (art122WeightPackingPrimaFacie.reading.source.provision.article.base,
        art122WeightPackingPrimaFacie.reading.source.provision.paragraph),
     (art122QuantityVolumeConditionEvidence.reading.source.provision.article.base,
        art122QuantityVolumeConditionEvidence.reading.source.provision.paragraph)] =
      [(122, "1"), (122, "2"), (122, "2")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.AirWaybillEvidentiaryEffect
