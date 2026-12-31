import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百二十四条：收货人的提货权利与义务

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百二十四条：

除本法第一百二十三条所列情形外，收货人于货物到达目的地点，并在缴付应付款项和履行运输条件后，有权要求承运人交付货物。

除另有约定外，承运人应当在货物到达后立即通知收货人，收货人应当及时提货。收货人逾期提货的，应当向承运人支付保管费等费用。

承运人承认货物已经遗失，或者货物在应当到达之日起七日后仍未到达的，收货人有权依据航空货物运输合同向承运人主张权利。

本法第一百二十三条和本条的规定，不影响托运人同收货人之间的相互关系，也不影响从托运人或者收货人获得权利的第三人之间的关系。

本模块分款及分句核验第124条：
- 第1款：非第123条所列情形 ∧ 货物到达目的地点 ∧ 缴付应付款项 ∧ 履行运输条件 → 收货人有权要求交付货物。
- 第2款第一句：非另有约定 ∧ 货物到达 ∧ 承运人立即通知收货人 → 承运人通知义务成立；收货人应当及时提货。
- 第2款第二句：收货人逾期提货 ∧ 支付保管费等费用 → 本句要求成立。
- 第3款：承运人承认货物遗失 ∨（应当到达之日起七日后仍未到达）→ 收货人有权依合同主张权利。
- 第4款：托运人同收货人之间的相互关系及第三人关系均不受影响。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 124, "1"⟩
  quotation := "除本法第一百二十三条所列情形外，收货人于货物到达目的地点，并在缴付应付款项和履行运输条件后，有权要求承运人交付货物。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 124, "2"⟩
  quotation := "除另有约定外，承运人应当在货物到达后立即通知收货人，收货人应当及时提货。收货人逾期提货的，应当向承运人支付保管费等费用。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 124, "3"⟩
  quotation := "承运人承认货物已经遗失，或者货物在应当到达之日起七日后仍未到达的，收货人有权依据航空货物运输合同向承运人主张权利。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 124, "4"⟩
  quotation := "本法第一百二十三条和本条的规定，不影响托运人同收货人之间的相互关系，也不影响从托运人或者收货人获得权利的第三人之间的关系。"

@[legal_model] structure ConsigneeDeliveryRightFacts where
  /-- 属于本法第一百二十三条所列情形之外。 -/
  notAmongArt123Situations : FactStatus
  /-- 货物到达目的地点。 -/
  cargoArrivedAtDestination : FactStatus
  /-- 缴付应付款项。 -/
  paidDueAmounts : FactStatus
  /-- 履行运输条件。 -/
  performedTransportConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124ConsigneeDeliveryRight :
    LegalModel (ConsigneeDeliveryRightFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "非第123条所列情形 ∧ 货物到达目的地点 ∧ 缴付应付款项 ∧ 履行运输条件的，第124条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第124条第1款四要件：非第123条情形、货物到达、缴付款项与履行运输条件的认定由外部事实或有权解释核定；第123条具体情形不在本模型。"
     externalFacts := ["是否属于本法第一百二十三条所列情形之外，货物是否到达目的地点，收货人是否缴付应付款项，是否履行运输条件。"] },
   fun f =>
     ((f.notAmongArt123Situations.and f.cargoArrivedAtDestination).and
        f.paidDueAmounts).and f.performedTransportConditions⟩

theorem art124_consignee_delivery_right_iff (f : ConsigneeDeliveryRightFacts) :
    art124ConsigneeDeliveryRight.expected f = .established ↔
      (f.notAmongArt123Situations = .established ∧
        f.cargoArrivedAtDestination = .established ∧
        f.paidDueAmounts = .established ∧
        f.performedTransportConditions = .established) := by
  unfold art124ConsigneeDeliveryRight
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art124_consignee_delivery_right_negated_iff (f : ConsigneeDeliveryRightFacts) :
    art124ConsigneeDeliveryRight.expected f = .negated ↔
      (f.notAmongArt123Situations = .negated ∨
        f.cargoArrivedAtDestination = .negated ∨
        f.paidDueAmounts = .negated ∨
        f.performedTransportConditions = .negated) := by
  unfold art124ConsigneeDeliveryRight
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art124_consignee_delivery_right_edges :
    art124ConsigneeDeliveryRight.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art124ConsigneeDeliveryRight.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art124ConsigneeDeliveryRight.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art124ConsigneeDeliveryRight.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art124ConsigneeDeliveryRight.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art124ConsigneeDeliveryRight.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierArrivalNoticeFacts where
  /-- 另有约定。 -/
  otherAgreement : FactStatus
  /-- 货物到达。 -/
  cargoArrived : FactStatus
  /-- 承运人立即通知收货人。 -/
  carrierImmediatelyNotifiesConsignee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124CarrierArrivalNotice :
    LegalModel (CarrierArrivalNoticeFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "非另有约定 ∧ 货物到达 ∧ 承运人立即通知收货人的，第124条第2款第一句的承运人通知义务要求成立；否则不成立。"
     scopeNote := "只核第124条第2款第一句：另有约定、货物到达与立即通知的认定（含“立即”）由外部事实或有权解释核定。"
     externalFacts := ["是否另有约定，货物是否到达，承运人是否立即通知收货人。"] },
   fun f =>
     f.otherAgreement.not.and (f.cargoArrived.and f.carrierImmediatelyNotifiesConsignee)⟩

theorem art124_carrier_arrival_notice_iff (f : CarrierArrivalNoticeFacts) :
    art124CarrierArrivalNotice.expected f = .established ↔
      (f.otherAgreement = .negated ∧
        f.cargoArrived = .established ∧
        f.carrierImmediatelyNotifiesConsignee = .established) := by
  unfold art124CarrierArrivalNotice
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art124_carrier_arrival_notice_negated_iff (f : CarrierArrivalNoticeFacts) :
    art124CarrierArrivalNotice.expected f = .negated ↔
      (f.otherAgreement = .established ∨
        f.cargoArrived = .negated ∨
        f.carrierImmediatelyNotifiesConsignee = .negated) := by
  unfold art124CarrierArrivalNotice
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art124_carrier_arrival_notice_edges :
    art124CarrierArrivalNotice.expected ⟨.negated, .established, .established⟩ = .established ∧
    art124CarrierArrivalNotice.expected ⟨.established, .established, .established⟩ = .negated ∧
    art124CarrierArrivalNotice.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art124CarrierArrivalNotice.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art124CarrierArrivalNotice.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure TimelyPickupFacts where
  /-- 收货人及时提货。 -/
  consigneePicksUpTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124ConsigneeTimelyPickup :
    LegalModel (TimelyPickupFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "收货人应当及时提货的，第124条第2款第一句的提货义务要求成立；否则不成立。"
     scopeNote := "只核第124条第2款第一句的收货人及时提货义务：及时提货的认定由外部事实或有权解释核定。"
     externalFacts := ["收货人是否及时提货。"] },
   fun f => f.consigneePicksUpTimely⟩

theorem art124_consignee_timely_pickup_iff (f : TimelyPickupFacts) :
    art124ConsigneeTimelyPickup.expected f = .established ↔
      f.consigneePicksUpTimely = .established := by
  unfold art124ConsigneeTimelyPickup
  rfl

theorem art124_consignee_timely_pickup_negated_iff (f : TimelyPickupFacts) :
    art124ConsigneeTimelyPickup.expected f = .negated ↔
      f.consigneePicksUpTimely = .negated := by
  unfold art124ConsigneeTimelyPickup
  rfl

theorem art124_consignee_timely_pickup_edges :
    art124ConsigneeTimelyPickup.expected ⟨.established⟩ = .established ∧
    art124ConsigneeTimelyPickup.expected ⟨.negated⟩ = .negated ∧
    art124ConsigneeTimelyPickup.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure OverduePickupFeesFacts where
  /-- 收货人逾期提货。 -/
  consigneeOverduePickup : FactStatus
  /-- 向承运人支付保管费等费用。 -/
  paysStorageAndOtherCosts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124ConsigneeOverdueFees :
    LegalModel (OverduePickupFeesFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "收货人逾期提货 ∧ 向承运人支付保管费等费用的，第124条第2款第二句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第124条第2款第二句两要件：逾期提货与支付保管费等费用的认定由外部事实或有权解释核定。"
     externalFacts := ["收货人是否逾期提货，是否向承运人支付保管费等费用。"] },
   fun f =>
     f.consigneeOverduePickup.and f.paysStorageAndOtherCosts⟩

theorem art124_consignee_overdue_fees_iff (f : OverduePickupFeesFacts) :
    art124ConsigneeOverdueFees.expected f = .established ↔
      (f.consigneeOverduePickup = .established ∧
        f.paysStorageAndOtherCosts = .established) := by
  unfold art124ConsigneeOverdueFees
  simp only [FactStatus.and_eq_established_iff]

theorem art124_consignee_overdue_fees_negated_iff (f : OverduePickupFeesFacts) :
    art124ConsigneeOverdueFees.expected f = .negated ↔
      (f.consigneeOverduePickup = .negated ∨
        f.paysStorageAndOtherCosts = .negated) := by
  unfold art124ConsigneeOverdueFees
  simp only [FactStatus.and_eq_negated_iff]

theorem art124_consignee_overdue_fees_edges :
    art124ConsigneeOverdueFees.expected ⟨.established, .established⟩ = .established ∧
    art124ConsigneeOverdueFees.expected ⟨.negated, .established⟩ = .negated ∧
    art124ConsigneeOverdueFees.expected ⟨.established, .negated⟩ = .negated ∧
    art124ConsigneeOverdueFees.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ConsigneeClaimOnLossFacts where
  /-- 承运人承认货物已经遗失。 -/
  carrierAcknowledgesCargoLost : FactStatus
  /-- 货物在应当到达之日起已届满的天数（自然日，精确整数）。 -/
  daysSinceDueArrival : Nat
  /-- 货物仍未到达。 -/
  cargoStillNotArrived : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124ConsigneeClaimOnLoss :
    LegalModel (ConsigneeClaimOnLossFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "承运人承认货物已经遗失 ∨（应当到达之日起七日后（daysSinceDueArrival ≥ 7）∧ 货物仍未到达）的，收货人有权依据航空货物运输合同向承运人主张权利，第124条第3款要求成立；否则不成立。"
     scopeNote := "只核第124条第3款：承认遗失、应到达日、经过七日与仍未到达的认定由外部事实或有权解释核定；期间以精确整数天数表达。"
     externalFacts := ["承运人是否承认货物已经遗失，应当到达之日起已届满的天数，货物是否仍未到达。"] },
   fun f =>
     f.carrierAcknowledgesCargoLost.or
       ((FactStatus.ofBool (decide (7 ≤ f.daysSinceDueArrival))).and
         f.cargoStillNotArrived)⟩

theorem art124_consignee_claim_on_loss_iff (f : ConsigneeClaimOnLossFacts) :
    art124ConsigneeClaimOnLoss.expected f = .established ↔
      (f.carrierAcknowledgesCargoLost = .established ∨
        (7 ≤ f.daysSinceDueArrival ∧ f.cargoStillNotArrived = .established)) := by
  unfold art124ConsigneeClaimOnLoss
  by_cases h : 7 ≤ f.daysSinceDueArrival <;>
    simp [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.ofBool, h]

theorem art124_consignee_claim_on_loss_negated_iff (f : ConsigneeClaimOnLossFacts) :
    art124ConsigneeClaimOnLoss.expected f = .negated ↔
      (f.carrierAcknowledgesCargoLost = .negated ∧
        (¬ 7 ≤ f.daysSinceDueArrival ∨ f.cargoStillNotArrived = .negated)) := by
  unfold art124ConsigneeClaimOnLoss
  by_cases h : 7 ≤ f.daysSinceDueArrival <;>
    simp [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool, h]

theorem art124_consignee_claim_on_loss_edges :
    art124ConsigneeClaimOnLoss.expected ⟨.established, 0, .negated⟩ = .established ∧
    art124ConsigneeClaimOnLoss.expected ⟨.negated, 7, .established⟩ = .established ∧
    art124ConsigneeClaimOnLoss.expected ⟨.negated, 8, .established⟩ = .established ∧
    art124ConsigneeClaimOnLoss.expected ⟨.negated, 6, .established⟩ = .negated ∧
    art124ConsigneeClaimOnLoss.expected ⟨.negated, 7, .negated⟩ = .negated ∧
    art124ConsigneeClaimOnLoss.expected ⟨.undetermined, 6, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RelationshipPreservedFacts where
  /-- 托运人同收货人之间的相互关系不受影响。 -/
  consignorConsigneeRelationshipUnaffected : FactStatus
  /-- 从托运人或者收货人获得权利的第三人之间的关系不受影响。 -/
  thirdPartyRelationshipUnaffected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124RelationshipPreserved :
    LegalModel (RelationshipPreservedFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "托运人同收货人之间的相互关系及从托运人或者收货人获得权利的第三人之间的关系均不受影响的，第124条第4款要求成立；否则不成立。"
     scopeNote := "只核第124条第4款：两类关系是否受影响的认定由外部事实或有权解释核定。"
     externalFacts := ["托运人同收货人之间的相互关系是否受影响，从托运人或者收货人获得权利的第三人之间的关系是否受影响。"] },
   fun f =>
     f.consignorConsigneeRelationshipUnaffected.and
       f.thirdPartyRelationshipUnaffected⟩

theorem art124_relationship_preserved_iff (f : RelationshipPreservedFacts) :
    art124RelationshipPreserved.expected f = .established ↔
      (f.consignorConsigneeRelationshipUnaffected = .established ∧
        f.thirdPartyRelationshipUnaffected = .established) := by
  unfold art124RelationshipPreserved
  simp only [FactStatus.and_eq_established_iff]

theorem art124_relationship_preserved_negated_iff (f : RelationshipPreservedFacts) :
    art124RelationshipPreserved.expected f = .negated ↔
      (f.consignorConsigneeRelationshipUnaffected = .negated ∨
        f.thirdPartyRelationshipUnaffected = .negated) := by
  unfold art124RelationshipPreserved
  simp only [FactStatus.and_eq_negated_iff]

theorem art124_relationship_preserved_edges :
    art124RelationshipPreserved.expected ⟨.established, .established⟩ = .established ∧
    art124RelationshipPreserved.expected ⟨.negated, .established⟩ = .negated ∧
    art124RelationshipPreserved.expected ⟨.established, .negated⟩ = .negated ∧
    art124RelationshipPreserved.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art124ConsigneeDeliveryRight.reading.source.provision.article.base,
        art124ConsigneeDeliveryRight.reading.source.provision.paragraph),
     (art124CarrierArrivalNotice.reading.source.provision.article.base,
        art124CarrierArrivalNotice.reading.source.provision.paragraph),
     (art124ConsigneeTimelyPickup.reading.source.provision.article.base,
        art124ConsigneeTimelyPickup.reading.source.provision.paragraph),
     (art124ConsigneeOverdueFees.reading.source.provision.article.base,
        art124ConsigneeOverdueFees.reading.source.provision.paragraph),
     (art124ConsigneeClaimOnLoss.reading.source.provision.article.base,
        art124ConsigneeClaimOnLoss.reading.source.provision.paragraph),
     (art124RelationshipPreserved.reading.source.provision.article.base,
        art124RelationshipPreserved.reading.source.provision.paragraph)] =
      [(124, "1"), (124, "2"), (124, "2"), (124, "2"), (124, "3"), (124, "4")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights
