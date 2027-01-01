import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海上交通安全法》第七十四条：遇险应变与弃船义务

现行《中华人民共和国海上交通安全法》（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）第七十四条：

遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。

船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。

船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。

第一款限所有人、经营人或管理人的防损减污履行。第三款核验船长决定弃船后的履行。
第二款单独推导乘客的配合义务与对特定信息的知情权，再核对实际配合及是否尚未获知。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 74, "1"⟩
  quotation := "遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 74, "2"⟩
  quotation := "船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 74, "3"⟩
  quotation := "船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。"

@[legal_model] structure OwnerPreventLossFacts where
  /-- 船舶、海上设施遇险。 -/
  vesselOrOffshoreFacilityInDistress : FactStatus
  /-- 所有人、经营人或者管理人。 -/
  ownerOperatorOrManager : FactStatus
  /-- 采取有效措施防止、减少生命财产损失和海洋环境污染。 -/
  takesEffectiveMeasuresToPreventReduceLossAndPollution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74OwnerPreventLoss :
    LegalModel (OwnerPreventLossFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "遇险 ∧ 所有人经营人或管理人 ∧ 采取有效措施防止减少损失和污染的，该主体已落实本款所指措施。"
     scopeNote := "本项不单独核验船舶、海上设施自身的履行。遇险、义务主体与有效措施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否船舶、海上设施遇险，是否属于所有人、经营人或管理人，是否采取有效措施防止、减少生命财产损失和海洋环境污染。"] },
   fun f =>
     (f.vesselOrOffshoreFacilityInDistress.and
        f.ownerOperatorOrManager).and
        f.takesEffectiveMeasuresToPreventReduceLossAndPollution⟩

theorem art74_owner_prevent_loss_iff (f : OwnerPreventLossFacts) :
    art74OwnerPreventLoss.expected f = .established ↔
      (f.vesselOrOffshoreFacilityInDistress = .established ∧
        f.ownerOperatorOrManager = .established ∧
        f.takesEffectiveMeasuresToPreventReduceLossAndPollution = .established) := by
  unfold art74OwnerPreventLoss
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art74_owner_prevent_loss_negated_iff (f : OwnerPreventLossFacts) :
    art74OwnerPreventLoss.expected f = .negated ↔
      (f.vesselOrOffshoreFacilityInDistress = .negated ∨
        f.ownerOperatorOrManager = .negated ∨
        f.takesEffectiveMeasuresToPreventReduceLossAndPollution = .negated) := by
  unfold art74OwnerPreventLoss
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art74_owner_prevent_loss_edges :
    art74OwnerPreventLoss.expected ⟨.established, .established, .established⟩ = .established ∧
    art74OwnerPreventLoss.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art74OwnerPreventLoss.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art74OwnerPreventLoss.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art74OwnerPreventLoss.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure PassengerFacts where
  /-- 船舶遇险。 -/
  vesselInDistress : FactStatus
  /-- 所查人员是该船乘客。 -/
  isPassenger : FactStatus
  /-- 服从船长指挥。 -/
  obeysCaptain : FactStatus
  /-- 配合采取相关应急措施。 -/
  cooperatesWithEmergencyMeasures : FactStatus
  /-- 待查信息属于必要的险情信息。 -/
  informationNecessaryForDistress : FactStatus
  /-- 该乘客已获知这项信息。 -/
  informationReceived : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74PassengerDuty :
    LegalModel (PassengerFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。"
     scopeNote := "从遇险和乘客身份判断义务适用，实际履行另查。"
     externalFacts := ["该船遇险和乘客身份。"] },
   fun f => f.vesselInDistress.and f.isPassenger⟩

theorem art74_passenger_duty_iff (f : PassengerFacts) :
    art74PassengerDuty.expected f = .established ↔
      f.vesselInDistress = .established ∧
      f.isPassenger = .established := by
  unfold art74PassengerDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art74_passenger_duty_negated_iff (f : PassengerFacts) :
    art74PassengerDuty.expected f = .negated ↔
      f.vesselInDistress = .negated ∨
      f.isPassenger = .negated := by
  unfold art74PassengerDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art74_passenger_duty_edges :
    art74PassengerDuty.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .undetermined, .undetermined, .established, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.established, .established, .established, .established, .undetermined, .established⟩ = .established ∧
    art74PassengerDuty.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerDuty.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerDuty.expected ⟨.established, .undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art74PassengerDuty.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by decide

@[legal_model] def art74PassengerCooperation :
    LegalModel (PassengerFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "乘客负有该项义务且服从指挥并配合采取相关应急措施。"
     scopeNote := "履行结果被否定须与义务是否适用对照，不能否定乘客知情权。"
     externalFacts := ["遇险、乘客身份、服从指挥与实际配合。"] },
   fun f => (art74PassengerDuty.expected f).and (f.obeysCaptain.and f.cooperatesWithEmergencyMeasures)⟩

theorem art74_passenger_cooperation_iff (f : PassengerFacts) :
    art74PassengerCooperation.expected f = .established ↔
      art74PassengerDuty.expected f = .established ∧
      (f.obeysCaptain = .established ∧ f.cooperatesWithEmergencyMeasures = .established) := by
  unfold art74PassengerCooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art74_passenger_cooperation_negated_iff (f : PassengerFacts) :
    art74PassengerCooperation.expected f = .negated ↔
      art74PassengerDuty.expected f = .negated ∨
      (f.obeysCaptain = .negated ∨ f.cooperatesWithEmergencyMeasures = .negated) := by
  unfold art74PassengerCooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art74_passenger_cooperation_edges :
    art74PassengerCooperation.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .established, .undetermined, .undetermined, .established, .established⟩ = .undetermined ∧
    art74PassengerCooperation.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩ = .undetermined ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.established, .established, .established, .established, .undetermined, .established⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art74PassengerCooperation.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by decide

@[legal_model] def art74PassengerRight :
    LegalModel (PassengerFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "船舶遇险时，该船乘客有权获知必要的险情信息。"
     scopeNote := "按所查信息逐项判断。不以本人服从、配合或已获知为前提。"
     externalFacts := ["船舶遇险、乘客身份和该信息的必要性。"] },
   fun f => f.vesselInDistress.and (f.isPassenger.and f.informationNecessaryForDistress)⟩

theorem art74_passenger_right_iff (f : PassengerFacts) :
    art74PassengerRight.expected f = .established ↔
      f.vesselInDistress = .established ∧
      (f.isPassenger = .established ∧ f.informationNecessaryForDistress = .established) := by
  unfold art74PassengerRight
  simp only [FactStatus.and_eq_established_iff]

theorem art74_passenger_right_negated_iff (f : PassengerFacts) :
    art74PassengerRight.expected f = .negated ↔
      f.vesselInDistress = .negated ∨
      (f.isPassenger = .negated ∨ f.informationNecessaryForDistress = .negated) := by
  unfold art74PassengerRight
  simp only [FactStatus.and_eq_negated_iff]

theorem art74_passenger_right_edges :
    art74PassengerRight.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .undetermined, .undetermined, .established, .established⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art74PassengerRight.expected ⟨.established, .established, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    art74PassengerRight.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerRight.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art74PassengerRight.expected ⟨.established, .undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art74PassengerRight.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by decide

@[legal_model] def art74NecessaryInformationMissing :
    LegalModel (PassengerFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal]
     conclusion := "乘客对这项必要险情信息享有知情权且尚未获知。"
     scopeNote := "只标明信息未到达，不据此推断具体责任人、过错或赔偿。已获知与是否享有权利须分开。"
     externalFacts := ["知情权所需三项事实及实际获知情况。"] },
   fun f => (art74PassengerRight.expected f).and (f.informationReceived.not)⟩

theorem art74_necessary_information_missing_iff (f : PassengerFacts) :
    art74NecessaryInformationMissing.expected f = .established ↔
      art74PassengerRight.expected f = .established ∧
      f.informationReceived = .negated := by
  unfold art74NecessaryInformationMissing
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art74_necessary_information_missing_negated_iff (f : PassengerFacts) :
    art74NecessaryInformationMissing.expected f = .negated ↔
      art74PassengerRight.expected f = .negated ∨
      f.informationReceived = .established := by
  unfold art74NecessaryInformationMissing
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art74_necessary_information_missing_edges :
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .undetermined, .undetermined, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .established ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩ = .established ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .established, .established, .undetermined⟩ = .undetermined ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .established, .established, .established, .undetermined, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.established, .undetermined, .established, .established, .established, .established⟩ = .negated ∧
    art74NecessaryInformationMissing.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .negated := by decide

theorem art74_right_independent (f : PassengerFacts) (obey cooperate received : FactStatus) :
    art74PassengerRight.expected { f with
      obeysCaptain := obey
      cooperatesWithEmergencyMeasures := cooperate
      informationReceived := received } = art74PassengerRight.expected f := rfl

@[legal_model] structure CaptainAbandonShipFacts where
  /-- 船长决定弃船。 -/
  captainDecidesToAbandonShip : FactStatus
  /-- 组织乘客、船员依次离船。 -/
  organizesPassengersAndCrewToLeaveInOrder : FactStatus
  /-- 尽力抢救法定航行资料。 -/
  triesToRescueStatutoryNavigationDocuments : FactStatus
  /-- 船长应当最后离船。 -/
  captainLeavesLast : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74CaptainAbandonShip :
    LegalModel (CaptainAbandonShipFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "船长决定弃船 ∧ 组织乘客船员依次离船 ∧ 尽力抢救法定航行资料 ∧ 船长最后离船的，属于本款适用且三项要求均落实的情形。"
     scopeNote := "只核第74条第3款四要件：弃船决定、组织离船、抢救资料与船长最后离船的认定由外部事实或有权解释核定。"
     externalFacts := ["是否船长决定弃船，是否组织乘客船员依次离船，是否尽力抢救法定航行资料，是否船长最后离船。"] },
   fun f =>
     ((f.captainDecidesToAbandonShip.and
        f.organizesPassengersAndCrewToLeaveInOrder).and
        f.triesToRescueStatutoryNavigationDocuments).and
        f.captainLeavesLast⟩

theorem art74_captain_abandon_ship_iff (f : CaptainAbandonShipFacts) :
    art74CaptainAbandonShip.expected f = .established ↔
      (f.captainDecidesToAbandonShip = .established ∧
        f.organizesPassengersAndCrewToLeaveInOrder = .established ∧
        f.triesToRescueStatutoryNavigationDocuments = .established ∧
        f.captainLeavesLast = .established) := by
  unfold art74CaptainAbandonShip
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art74_captain_abandon_ship_negated_iff (f : CaptainAbandonShipFacts) :
    art74CaptainAbandonShip.expected f = .negated ↔
      (f.captainDecidesToAbandonShip = .negated ∨
        f.organizesPassengersAndCrewToLeaveInOrder = .negated ∨
        f.triesToRescueStatutoryNavigationDocuments = .negated ∨
        f.captainLeavesLast = .negated) := by
  unfold art74CaptainAbandonShip
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art74_captain_abandon_ship_edges :
    art74CaptainAbandonShip.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art74CaptainAbandonShip.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art74CaptainAbandonShip.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art74CaptainAbandonShip.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art74CaptainAbandonShip.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art74CaptainAbandonShip.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

example :
    [art74OwnerPreventLoss.reading.source,
     art74PassengerDuty.reading.source,
     art74PassengerCooperation.reading.source,
     art74PassengerRight.reading.source,
     art74NecessaryInformationMissing.reading.source,
     art74CaptainAbandonShip.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(74, "1"), (74, "2"), (74, "2"), (74, "2"), (74, "2"), (74, "3")] := rfl

end CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties
