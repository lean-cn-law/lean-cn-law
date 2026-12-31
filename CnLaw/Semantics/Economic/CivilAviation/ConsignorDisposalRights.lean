import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第一百二十三条：托运人的货物处置权

现行《中华人民共和国民用航空法》（`cn_05_024`，2025-12-27 修订，2026-07-01 施行）第一百二十三条：

托运人在履行航空货物运输合同规定的义务的条件下，有权在出发地机场或者目的地机场将货物提回，或者在途中经停时中止运输，或者在目的地点或者途中要求将货物交给非航空货运单上指定的收货人，或者要求将货物运回出发地机场；但是，托运人不得因行使此种权利而使承运人或者其他托运人遭受损失，并应当偿付由此产生的费用。

托运人的指示不能执行的，承运人应当立即通知托运人。

承运人按照托运人的指示处理货物，没有要求托运人出示其所收执的航空货运单，给该航空货运单的合法持有人造成损失的，承运人应当承担责任，但是不妨碍承运人向托运人追偿。

收货人的权利依照本法第一百二十四条规定开始时，托运人的权利即告终止；但是，收货人拒绝接受货物，或者承运人无法同收货人联系的，托运人恢复其对货物的处置权。

本模块分款核验第123条：
- 第1款前段：履行合同义务 ∧ 行使列举处置权 → 处置权成立。
- 第1款但书：不得因行使权利致承运人或其他托运人损失 ∧ 偿付由此产生的费用。
- 第2款：指示不能执行 ∧ 立即通知托运人。
- 第3款：按照指示处理货物 ∧ 未要求出示航空货运单 ∧ 给合法持有人造成损失 → 承运人承担责任；不妨碍向托运人追偿。
- 第4款：收货人权利开始 ∧ 未（拒绝接受货物 ∨ 承运人无法联系收货人）→ 托运人权利终止。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 123, "1"⟩
  quotation := "托运人在履行航空货物运输合同规定的义务的条件下，有权在出发地机场或者目的地机场将货物提回，或者在途中经停时中止运输，或者在目的地点或者途中要求将货物交给非航空货运单上指定的收货人，或者要求将货物运回出发地机场；但是，托运人不得因行使此种权利而使承运人或者其他托运人遭受损失，并应当偿付由此产生的费用。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 123, "2"⟩
  quotation := "托运人的指示不能执行的，承运人应当立即通知托运人。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 123, "3"⟩
  quotation := "承运人按照托运人的指示处理货物，没有要求托运人出示其所收执的航空货运单，给该航空货运单的合法持有人造成损失的，承运人应当承担责任，但是不妨碍承运人向托运人追偿。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2025-12-27", 123, "4"⟩
  quotation := "收货人的权利依照本法第一百二十四条规定开始时，托运人的权利即告终止；但是，收货人拒绝接受货物，或者承运人无法同收货人联系的，托运人恢复其对货物的处置权。"

@[legal_model] structure DisposalRightFacts where
  /-- 托运人履行航空货物运输合同规定的义务。 -/
  performedContractObligations : FactStatus
  /-- 行使第123条第1款列举的货物处置权。 -/
  exercisesEnumeratedDisposalRight : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123ConsignorDisposalRight :
    LegalModel (DisposalRightFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "履行航空货物运输合同规定的义务 ∧ 行使所列货物处置权的，第123条第1款前段要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第123条第1款前段两要件：履行合同义务与行使列举处置权的认定由外部事实或有权解释核定。"
     externalFacts := ["托运人是否履行航空货物运输合同规定的义务，是否行使第123条第1款列举的货物处置权。"] },
   fun f =>
     f.performedContractObligations.and f.exercisesEnumeratedDisposalRight⟩

theorem art123_consignor_disposal_right_iff (f : DisposalRightFacts) :
    art123ConsignorDisposalRight.expected f = .established ↔
      (f.performedContractObligations = .established ∧
        f.exercisesEnumeratedDisposalRight = .established) := by
  unfold art123ConsignorDisposalRight
  simp only [FactStatus.and_eq_established_iff]

theorem art123_consignor_disposal_right_negated_iff (f : DisposalRightFacts) :
    art123ConsignorDisposalRight.expected f = .negated ↔
      (f.performedContractObligations = .negated ∨
        f.exercisesEnumeratedDisposalRight = .negated) := by
  unfold art123ConsignorDisposalRight
  simp only [FactStatus.and_eq_negated_iff]

theorem art123_consignor_disposal_right_edges :
    art123ConsignorDisposalRight.expected ⟨.established, .established⟩ = .established ∧
    art123ConsignorDisposalRight.expected ⟨.negated, .established⟩ = .negated ∧
    art123ConsignorDisposalRight.expected ⟨.established, .negated⟩ = .negated ∧
    art123ConsignorDisposalRight.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DisposalRightProvisoFacts where
  /-- 因行使权利使承运人或者其他托运人遭受损失。 -/
  causesLossToCarrierOrOtherConsignor : FactStatus
  /-- 偿付由此产生的费用。 -/
  paysResultingCosts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123DisposalRightProviso :
    LegalModel (DisposalRightProvisoFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "未因行使权利使承运人或者其他托运人遭受损失 ∧ 偿付由此产生的费用的，第123条第1款但书要求成立；否则不成立。"
     scopeNote := "只核第123条第1款但书两要件：损失与费用及其偿付的认定由外部事实或有权解释核定。"
     externalFacts := ["是否因行使权利使承运人或者其他托运人遭受损失，是否偿付由此产生的费用。"] },
   fun f =>
     f.causesLossToCarrierOrOtherConsignor.not.and f.paysResultingCosts⟩

theorem art123_disposal_right_proviso_iff (f : DisposalRightProvisoFacts) :
    art123DisposalRightProviso.expected f = .established ↔
      (f.causesLossToCarrierOrOtherConsignor = .negated ∧
        f.paysResultingCosts = .established) := by
  unfold art123DisposalRightProviso
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art123_disposal_right_proviso_negated_iff (f : DisposalRightProvisoFacts) :
    art123DisposalRightProviso.expected f = .negated ↔
      (f.causesLossToCarrierOrOtherConsignor = .established ∨
        f.paysResultingCosts = .negated) := by
  unfold art123DisposalRightProviso
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art123_disposal_right_proviso_edges :
    art123DisposalRightProviso.expected ⟨.negated, .established⟩ = .established ∧
    art123DisposalRightProviso.expected ⟨.established, .established⟩ = .negated ∧
    art123DisposalRightProviso.expected ⟨.negated, .negated⟩ = .negated ∧
    art123DisposalRightProviso.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure InstructionNotificationFacts where
  /-- 托运人的指示不能执行。 -/
  consignorInstructionCannotBeExecuted : FactStatus
  /-- 承运人立即通知托运人。 -/
  carrierImmediatelyNotifiesConsignor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123InstructionNotification :
    LegalModel (InstructionNotificationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "托运人的指示不能执行 ∧ 承运人立即通知托运人的，第123条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第123条第2款两要件：指示不能执行与立即通知的认定（含“立即”）由外部事实或有权解释核定。"
     externalFacts := ["托运人的指示是否不能执行，承运人是否立即通知托运人。"] },
   fun f =>
     f.consignorInstructionCannotBeExecuted.and f.carrierImmediatelyNotifiesConsignor⟩

theorem art123_instruction_notification_iff (f : InstructionNotificationFacts) :
    art123InstructionNotification.expected f = .established ↔
      (f.consignorInstructionCannotBeExecuted = .established ∧
        f.carrierImmediatelyNotifiesConsignor = .established) := by
  unfold art123InstructionNotification
  simp only [FactStatus.and_eq_established_iff]

theorem art123_instruction_notification_negated_iff (f : InstructionNotificationFacts) :
    art123InstructionNotification.expected f = .negated ↔
      (f.consignorInstructionCannotBeExecuted = .negated ∨
        f.carrierImmediatelyNotifiesConsignor = .negated) := by
  unfold art123InstructionNotification
  simp only [FactStatus.and_eq_negated_iff]

theorem art123_instruction_notification_edges :
    art123InstructionNotification.expected ⟨.established, .established⟩ = .established ∧
    art123InstructionNotification.expected ⟨.negated, .established⟩ = .negated ∧
    art123InstructionNotification.expected ⟨.established, .negated⟩ = .negated ∧
    art123InstructionNotification.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierHandlingLiabilityFacts where
  /-- 承运人按照托运人的指示处理货物。 -/
  handlesCargoPerConsignorInstruction : FactStatus
  /-- 没有要求托运人出示其所收执的航空货运单。 -/
  doesNotRequireWaybillPresentation : FactStatus
  /-- 给航空货运单的合法持有人造成损失。 -/
  causesLossToLawfulWaybillHolder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123CarrierHandlingLiability :
    LegalModel (CarrierHandlingLiabilityFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "按照托运人的指示处理货物 ∧ 没有要求托运人出示其所收执的航空货运单 ∧ 给航空货运单合法持有人造成损失的，承运人应当承担责任，第123条第3款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第123条第3款三要件：按照指示处理、未要求出示单证及损失的认定由外部事实或有权解释核定；不妨碍向托运人追偿由单独模型核对。"
     externalFacts := ["承运人是否按照托运人的指示处理货物，是否要求托运人出示其所收执的航空货运单，是否给合法持有人造成损失。"] },
   fun f =>
     (f.handlesCargoPerConsignorInstruction.and
        f.doesNotRequireWaybillPresentation).and
        f.causesLossToLawfulWaybillHolder⟩

theorem art123_carrier_handling_liability_iff (f : CarrierHandlingLiabilityFacts) :
    art123CarrierHandlingLiability.expected f = .established ↔
      (f.handlesCargoPerConsignorInstruction = .established ∧
        f.doesNotRequireWaybillPresentation = .established ∧
        f.causesLossToLawfulWaybillHolder = .established) := by
  unfold art123CarrierHandlingLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art123_carrier_handling_liability_negated_iff (f : CarrierHandlingLiabilityFacts) :
    art123CarrierHandlingLiability.expected f = .negated ↔
      (f.handlesCargoPerConsignorInstruction = .negated ∨
        f.doesNotRequireWaybillPresentation = .negated ∨
        f.causesLossToLawfulWaybillHolder = .negated) := by
  unfold art123CarrierHandlingLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art123_carrier_handling_liability_edges :
    art123CarrierHandlingLiability.expected ⟨.established, .established, .established⟩ = .established ∧
    art123CarrierHandlingLiability.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art123CarrierHandlingLiability.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art123CarrierHandlingLiability.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art123CarrierHandlingLiability.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarrierRecoveryFacts where
  /-- 承运人承担责任不妨碍其向托运人追偿。 -/
  recoveryFromConsignorPreserved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123CarrierRecovery :
    LegalModel (CarrierRecoveryFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "承运人承担责任不妨碍其向托运人追偿的，第123条第3款但书要求成立；否则不成立。"
     scopeNote := "只核第123条第3款但书：追偿权及其行使由外部事实或有权解释核定。"
     externalFacts := ["承运人承担责任是否不妨碍其向托运人追偿。"] },
   fun f => f.recoveryFromConsignorPreserved⟩

theorem art123_carrier_recovery_iff (f : CarrierRecoveryFacts) :
    art123CarrierRecovery.expected f = .established ↔
      f.recoveryFromConsignorPreserved = .established := by
  unfold art123CarrierRecovery
  rfl

theorem art123_carrier_recovery_negated_iff (f : CarrierRecoveryFacts) :
    art123CarrierRecovery.expected f = .negated ↔
      f.recoveryFromConsignorPreserved = .negated := by
  unfold art123CarrierRecovery
  rfl

theorem art123_carrier_recovery_edges :
    art123CarrierRecovery.expected ⟨.established⟩ = .established ∧
    art123CarrierRecovery.expected ⟨.negated⟩ = .negated ∧
    art123CarrierRecovery.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ConsignorRightsTerminationFacts where
  /-- 收货人的权利依照本法第一百二十四条规定开始。 -/
  consigneeRightsBeginPerArt124 : FactStatus
  /-- 收货人拒绝接受货物。 -/
  consigneeRefusesAcceptance : FactStatus
  /-- 承运人无法同收货人联系。 -/
  carrierCannotContactConsignee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art123ConsignorRightsTermination :
    LegalModel (ConsignorRightsTerminationFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "收货人权利依照第124条开始 ∧ 未（收货人拒绝接受货物 ∨ 承运人无法同收货人联系）的，托运人的权利终止，第123条第4款要求成立；否则不成立。"
     scopeNote := "只核第123条第4款：收货人权利开始、拒绝接受及无法联系的认定由外部事实或有权解释核定；收货人权利依第124条的具体要件不在本模型。"
     externalFacts := ["收货人的权利是否依照第124条规定开始，收货人是否拒绝接受货物，承运人是否无法同收货人联系。"] },
   fun f =>
     f.consigneeRightsBeginPerArt124.and
       (f.consigneeRefusesAcceptance.or f.carrierCannotContactConsignee).not⟩

theorem art123_consignor_rights_termination_iff (f : ConsignorRightsTerminationFacts) :
    art123ConsignorRightsTermination.expected f = .established ↔
      (f.consigneeRightsBeginPerArt124 = .established ∧
        f.consigneeRefusesAcceptance = .negated ∧
        f.carrierCannotContactConsignee = .negated) := by
  unfold art123ConsignorRightsTermination
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art123_consignor_rights_termination_negated_iff (f : ConsignorRightsTerminationFacts) :
    art123ConsignorRightsTermination.expected f = .negated ↔
      (f.consigneeRightsBeginPerArt124 = .negated ∨
        f.consigneeRefusesAcceptance = .established ∨
        f.carrierCannotContactConsignee = .established) := by
  unfold art123ConsignorRightsTermination
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art123_consignor_rights_termination_edges :
    art123ConsignorRightsTermination.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art123ConsignorRightsTermination.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art123ConsignorRightsTermination.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art123ConsignorRightsTermination.expected ⟨.established, .established, .established⟩ = .negated ∧
    art123ConsignorRightsTermination.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art123ConsignorRightsTermination.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art123ConsignorRightsTermination.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art123ConsignorDisposalRight.reading.source.provision.article.base,
        art123ConsignorDisposalRight.reading.source.provision.paragraph),
     (art123DisposalRightProviso.reading.source.provision.article.base,
        art123DisposalRightProviso.reading.source.provision.paragraph),
     (art123InstructionNotification.reading.source.provision.article.base,
        art123InstructionNotification.reading.source.provision.paragraph),
     (art123CarrierHandlingLiability.reading.source.provision.article.base,
        art123CarrierHandlingLiability.reading.source.provision.paragraph),
     (art123CarrierRecovery.reading.source.provision.article.base,
        art123CarrierRecovery.reading.source.provision.paragraph),
     (art123ConsignorRightsTermination.reading.source.provision.article.base,
        art123ConsignorRightsTermination.reading.source.provision.paragraph)] =
      [(123, "1"), (123, "1"), (123, "2"), (123, "3"), (123, "3"), (123, "4")] := rfl

end CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights
