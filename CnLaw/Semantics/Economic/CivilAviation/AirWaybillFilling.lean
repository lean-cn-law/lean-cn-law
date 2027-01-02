import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百一十九条：航空货运单的填写

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百一十九条：

托运人应当填写航空货运单，连同货物交给承运人。

承运人根据托运人的请求填写航空货运单的，在没有相反证据的情况下，应当视为代托运人填写。

本模块分两款核验第119条：
- 第1款：托运人填写航空货运单 ∧ 连同货物交给承运人 → 第119条第1款要求成立。
- 第2款：承运人根据托运人的请求填写航空货运单 ∧ 没有相反证据 → 视为代托运人填写，第119条第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 119, "1"⟩
  quotation := "托运人应当填写航空货运单，连同货物交给承运人。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 119, "2"⟩
  quotation := "承运人根据托运人的请求填写航空货运单的，在没有相反证据的情况下，应当视为代托运人填写。"

@[legal_model] structure ConsignorFillingFacts where
  /-- 托运人填写航空货运单。 -/
  consignorFillsAirWaybill : FactStatus
  /-- 连同货物交给承运人。 -/
  deliversWithCargoToCarrier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119ConsignorFilling :
    LegalModel (ConsignorFillingFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "托运人填写航空货运单 ∧ 连同货物交给承运人的，第119条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第119条第1款两要件：填写航空货运单与连同货物交付承运人的认定由外部事实或有权解释核定。"
     externalFacts := ["托运人是否填写航空货运单，是否连同货物交给承运人。"] },
   fun f =>
     f.consignorFillsAirWaybill.and f.deliversWithCargoToCarrier⟩

theorem art119_consignor_filling_iff (f : ConsignorFillingFacts) :
    art119ConsignorFilling.expected f = .established ↔
      (f.consignorFillsAirWaybill = .established ∧
        f.deliversWithCargoToCarrier = .established) := by
  unfold art119ConsignorFilling
  simp only [FactStatus.and_eq_established_iff]

theorem art119_consignor_filling_negated_iff (f : ConsignorFillingFacts) :
    art119ConsignorFilling.expected f = .negated ↔
      (f.consignorFillsAirWaybill = .negated ∨
        f.deliversWithCargoToCarrier = .negated) := by
  unfold art119ConsignorFilling
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_consignor_filling_edges :
    art119ConsignorFilling.expected ⟨.established, .established⟩ = .established ∧
    art119ConsignorFilling.expected ⟨.negated, .established⟩ = .negated ∧
    art119ConsignorFilling.expected ⟨.established, .negated⟩ = .negated ∧
    art119ConsignorFilling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierFillingFacts where
  /-- 承运人根据托运人的请求填写航空货运单。 -/
  carrierFillsAtConsignorRequest : FactStatus
  /-- 没有相反证据。 -/
  noContraryEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119CarrierFilling :
    LegalModel (CarrierFillingFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "承运人根据托运人的请求填写航空货运单 ∧ 没有相反证据的，视为代托运人填写，第119条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第119条第2款两要件：根据托运人请求填写与没有相反证据的认定由外部事实或有权解释核定。"
     externalFacts := ["承运人是否根据托运人的请求填写航空货运单，是否存在相反证据。"] },
   fun f =>
     f.carrierFillsAtConsignorRequest.and f.noContraryEvidence⟩

theorem art119_carrier_filling_iff (f : CarrierFillingFacts) :
    art119CarrierFilling.expected f = .established ↔
      (f.carrierFillsAtConsignorRequest = .established ∧
        f.noContraryEvidence = .established) := by
  unfold art119CarrierFilling
  simp only [FactStatus.and_eq_established_iff]

theorem art119_carrier_filling_negated_iff (f : CarrierFillingFacts) :
    art119CarrierFilling.expected f = .negated ↔
      (f.carrierFillsAtConsignorRequest = .negated ∨
        f.noContraryEvidence = .negated) := by
  unfold art119CarrierFilling
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_carrier_filling_edges :
    art119CarrierFilling.expected ⟨.established, .established⟩ = .established ∧
    art119CarrierFilling.expected ⟨.negated, .established⟩ = .negated ∧
    art119CarrierFilling.expected ⟨.established, .negated⟩ = .negated ∧
    art119CarrierFilling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art119ConsignorFilling.reading.source.provision.article.base,
        art119ConsignorFilling.reading.source.provision.paragraph),
     (art119CarrierFilling.reading.source.provision.article.base,
        art119CarrierFilling.reading.source.provision.paragraph)] =
      [(119, "1"), (119, "2")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.AirWaybillFilling
