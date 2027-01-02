import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百二十一条：航空货运单说明和声明的正确性责任

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百二十一条：

托运人应当对航空货运单上关于货物的说明和声明的正确性负责。

因航空货运单上的说明和声明不符合规定、不正确或者不完全，给承运人或者承运人对之负责的其他人造成损失的，托运人应当承担赔偿责任。

因承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全，给托运人或者托运人对之负责的其他人造成损失的，承运人应当承担赔偿责任。

本模块分三款核验第121条：
- 第1款：托运人对航空货运单上关于货物的说明和声明的正确性负责 → 第121条第1款要求成立。
- 第2款：（说明和声明不符合规定 ∨ 不正确 ∨ 不完全）∧ 给承运人或者承运人对之负责的其他人造成损失 → 托运人承担赔偿责任，第121条第2款要求成立。
- 第3款：（承运人填写的说明和声明不符合规定 ∨ 不正确 ∨ 不完全）∧ 给托运人或者托运人对之负责的其他人造成损失 → 承运人承担赔偿责任，第121条第3款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 121, "1"⟩
  quotation := "托运人应当对航空货运单上关于货物的说明和声明的正确性负责。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 121, "2"⟩
  quotation := "因航空货运单上的说明和声明不符合规定、不正确或者不完全，给承运人或者承运人对之负责的其他人造成损失的，托运人应当承担赔偿责任。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 121, "3"⟩
  quotation := "因承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全，给托运人或者托运人对之负责的其他人造成损失的，承运人应当承担赔偿责任。"

@[legal_model] structure ConsignorAccuracyFacts where
  /-- 托运人对航空货运单上关于货物的说明和声明的正确性负责。 -/
  consignorResponsibleForAccuracy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121ConsignorAccuracy :
    LegalModel (ConsignorAccuracyFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "托运人对航空货运单上关于货物的说明和声明的正确性负责的，第121条第1款要求成立；否则不成立。"
     scopeNote := "只核第121条第1款：托运人是否正确负责的认定由外部事实或有权解释核定。"
     externalFacts := ["托运人是否对航空货运单上关于货物的说明和声明的正确性负责。"] },
   fun f => f.consignorResponsibleForAccuracy⟩

theorem art121_consignor_accuracy_iff (f : ConsignorAccuracyFacts) :
    art121ConsignorAccuracy.expected f = .established ↔
      f.consignorResponsibleForAccuracy = .established := by
  unfold art121ConsignorAccuracy
  rfl

theorem art121_consignor_accuracy_negated_iff (f : ConsignorAccuracyFacts) :
    art121ConsignorAccuracy.expected f = .negated ↔
      f.consignorResponsibleForAccuracy = .negated := by
  unfold art121ConsignorAccuracy
  rfl

theorem art121_consignor_accuracy_edges :
    art121ConsignorAccuracy.expected ⟨.established⟩ = .established ∧
    art121ConsignorAccuracy.expected ⟨.negated⟩ = .negated ∧
    art121ConsignorAccuracy.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ConsignorLiabilityFacts where
  /-- 航空货运单上的说明和声明不符合规定、不正确或者不完全。 -/
  waybillParticularsDefective : FactStatus
  /-- 给承运人或者承运人对之负责的其他人造成损失。 -/
  lossToCarrierOrOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121ConsignorLiability :
    LegalModel (ConsignorLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "航空货运单上的说明和声明不符合规定、不正确或者不完全 ∧ 给承运人或者承运人对之负责的其他人造成损失的，托运人应当承担赔偿责任，第121条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第121条第2款两要件：说明和声明瑕疵及损失与因果的认定由外部事实或有权解释核定。"
     externalFacts := ["航空货运单上的说明和声明是否符合规定、正确、完全，是否给承运人或者承运人对之负责的其他人造成损失。"] },
   fun f =>
     f.waybillParticularsDefective.and f.lossToCarrierOrOthers⟩

theorem art121_consignor_liability_iff (f : ConsignorLiabilityFacts) :
    art121ConsignorLiability.expected f = .established ↔
      (f.waybillParticularsDefective = .established ∧
        f.lossToCarrierOrOthers = .established) := by
  unfold art121ConsignorLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art121_consignor_liability_negated_iff (f : ConsignorLiabilityFacts) :
    art121ConsignorLiability.expected f = .negated ↔
      (f.waybillParticularsDefective = .negated ∨
        f.lossToCarrierOrOthers = .negated) := by
  unfold art121ConsignorLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art121_consignor_liability_edges :
    art121ConsignorLiability.expected ⟨.established, .established⟩ = .established ∧
    art121ConsignorLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art121ConsignorLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art121ConsignorLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierLiabilityFacts where
  /-- 承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全。 -/
  carrierWaybillParticularsDefective : FactStatus
  /-- 给托运人或者托运人对之负责的其他人造成损失。 -/
  lossToConsignorOrOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121CarrierLiability :
    LegalModel (CarrierLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全 ∧ 给托运人或者托运人对之负责的其他人造成损失的，承运人应当承担赔偿责任，第121条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第121条第3款两要件：承运人填写内容瑕疵及损失与因果的认定由外部事实或有权解释核定。"
     externalFacts := ["承运人在航空货运单上填写的说明和声明是否符合规定、正确、完全，是否给托运人或者托运人对之负责的其他人造成损失。"] },
   fun f =>
     f.carrierWaybillParticularsDefective.and f.lossToConsignorOrOthers⟩

theorem art121_carrier_liability_iff (f : CarrierLiabilityFacts) :
    art121CarrierLiability.expected f = .established ↔
      (f.carrierWaybillParticularsDefective = .established ∧
        f.lossToConsignorOrOthers = .established) := by
  unfold art121CarrierLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art121_carrier_liability_negated_iff (f : CarrierLiabilityFacts) :
    art121CarrierLiability.expected f = .negated ↔
      (f.carrierWaybillParticularsDefective = .negated ∨
        f.lossToConsignorOrOthers = .negated) := by
  unfold art121CarrierLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art121_carrier_liability_edges :
    art121CarrierLiability.expected ⟨.established, .established⟩ = .established ∧
    art121CarrierLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art121CarrierLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art121CarrierLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art121ConsignorAccuracy.reading.source.provision.article.base,
        art121ConsignorAccuracy.reading.source.provision.paragraph),
     (art121ConsignorLiability.reading.source.provision.article.base,
        art121ConsignorLiability.reading.source.provision.paragraph),
     (art121CarrierLiability.reading.source.provision.article.base,
        art121CarrierLiability.reading.source.provision.paragraph)] =
      [(121, "1"), (121, "2"), (121, "3")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.AirWaybillParticularsLiability
