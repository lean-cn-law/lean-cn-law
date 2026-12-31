import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百一十八条：航空货运单的出具与效力

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百一十八条：

货物运输应当出具航空货运单，并经双方签名、盖章后生效。

托运人未能出示航空货运单、航空货运单不符合规定或者遗失，不影响运输合同的存在或者有效。

本模块分两款核验第118条：
- 第1款：货物运输 ∧ 出具航空货运单 ∧ 经双方签名、盖章 → 第118条第1款要求成立。
- 第2款：（托运人未能出示航空货运单 ∨ 航空货运单不符合规定 ∨ 航空货运单遗失）∧ 运输合同存在或者有效 → 第118条第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 118, "1"⟩
  quotation := "货物运输应当出具航空货运单，并经双方签名、盖章后生效。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 118, "2"⟩
  quotation := "托运人未能出示航空货运单、航空货运单不符合规定或者遗失，不影响运输合同的存在或者有效。"

@[legal_model] structure AirWaybillIssuanceFacts where
  /-- 货物运输。 -/
  airCargoTransport : FactStatus
  /-- 出具航空货运单。 -/
  airWaybillIssued : FactStatus
  /-- 经双方签名、盖章。 -/
  signedOrSealedByBothParties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118AirWaybillIssuance :
    LegalModel (AirWaybillIssuanceFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "货物运输 ∧ 出具航空货运单 ∧ 经双方签名、盖章的，第118条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第118条第1款三要件：货物运输、出具与签章认定由外部事实或有权解释核定。"
     externalFacts := ["是否货物运输，是否出具航空货运单，是否经双方签名、盖章。"] },
   fun f =>
     (f.airCargoTransport.and f.airWaybillIssued).and
       f.signedOrSealedByBothParties⟩

theorem art118_air_waybill_issuance_iff (f : AirWaybillIssuanceFacts) :
    art118AirWaybillIssuance.expected f = .established ↔
      (f.airCargoTransport = .established ∧
        f.airWaybillIssued = .established ∧
        f.signedOrSealedByBothParties = .established) := by
  unfold art118AirWaybillIssuance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art118_air_waybill_issuance_negated_iff (f : AirWaybillIssuanceFacts) :
    art118AirWaybillIssuance.expected f = .negated ↔
      (f.airCargoTransport = .negated ∨
        f.airWaybillIssued = .negated ∨
        f.signedOrSealedByBothParties = .negated) := by
  unfold art118AirWaybillIssuance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art118_air_waybill_issuance_edges :
    art118AirWaybillIssuance.expected ⟨.established, .established, .established⟩ = .established ∧
    art118AirWaybillIssuance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art118AirWaybillIssuance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art118AirWaybillIssuance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art118AirWaybillIssuance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure AirWaybillEffectFacts where
  /-- 托运人未能出示航空货运单。 -/
  consignorCannotPresentWaybill : FactStatus
  /-- 航空货运单不符合规定。 -/
  waybillNonCompliant : FactStatus
  /-- 航空货运单遗失。 -/
  waybillLost : FactStatus
  /-- 运输合同存在或者有效。 -/
  transportContractExistsOrValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118AirWaybillEffect :
    LegalModel (AirWaybillEffectFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "（托运人未能出示航空货运单 ∨ 航空货运单不符合规定 ∨ 航空货运单遗失）∧ 运输合同存在或者有效的，第118条第2款要求成立；情形均未发生或合同既不存在也无效的不成立。"
     scopeNote := "只核第118条第2款：三种情形与运输合同存在或者有效的认定由外部事实或有权解释核定；本款仅排除三种情形对合同存在或者有效的影响，不判断其他合同效力规则。"
     externalFacts := ["托运人是否未能出示航空货运单，航空货运单是否符合规定、是否遗失，运输合同是否存在或者有效。"] },
   fun f =>
     ((f.consignorCannotPresentWaybill.or f.waybillNonCompliant).or
        f.waybillLost).and f.transportContractExistsOrValid⟩

theorem art118_air_waybill_effect_iff (f : AirWaybillEffectFacts) :
    art118AirWaybillEffect.expected f = .established ↔
      ((f.consignorCannotPresentWaybill = .established ∨
          f.waybillNonCompliant = .established ∨
          f.waybillLost = .established) ∧
        f.transportContractExistsOrValid = .established) := by
  unfold art118AirWaybillEffect
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art118_air_waybill_effect_negated_iff (f : AirWaybillEffectFacts) :
    art118AirWaybillEffect.expected f = .negated ↔
      ((f.consignorCannotPresentWaybill = .negated ∧
          f.waybillNonCompliant = .negated ∧
          f.waybillLost = .negated) ∨
        f.transportContractExistsOrValid = .negated) := by
  unfold art118AirWaybillEffect
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art118_air_waybill_effect_edges :
    art118AirWaybillEffect.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art118AirWaybillEffect.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art118AirWaybillEffect.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art118AirWaybillEffect.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art118AirWaybillEffect.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art118AirWaybillEffect.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art118AirWaybillIssuance.reading.source.provision.article.base,
        art118AirWaybillIssuance.reading.source.provision.paragraph),
     (art118AirWaybillEffect.reading.source.provision.article.base,
        art118AirWaybillEffect.reading.source.provision.paragraph)] =
      [(118, "1"), (118, "2")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.AirWaybillEfficacy
