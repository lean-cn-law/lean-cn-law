import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海上交通安全法》第七十四条：遇险应变与弃船义务

现行《中华人民共和国海上交通安全法》（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）第七十四条：

遇险的船舶、海上设施及其所有人、经营人或者管理人应当采取有效措施防止、减少生命财产损失和海洋环境污染。

船舶遇险时，乘客应当服从船长指挥，配合采取相关应急措施。乘客有权获知必要的险情信息。

船长决定弃船时，应当组织乘客、船员依次离船，并尽力抢救法定航行资料。船长应当最后离船。

本模块分三款核验第74条：
- 第1款：遇险 ∧ 所有人经营人或管理人采取有效措施防止减少损失和污染。
- 第2款：船舶遇险 ∧ 乘客服从船长指挥并配合应急措施 ∧ 乘客有权获知必要险情信息。
- 第3款：船长决定弃船 ∧ 组织乘客船员依次离船 ∧ 尽力抢救法定航行资料 ∧ 船长最后离船。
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
     conclusion := "遇险 ∧ 所有人经营人或管理人 ∧ 采取有效措施防止减少损失和污染的，第74条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第74条第1款三要件：遇险、义务主体与有效措施的认定由外部事实或有权解释核定。"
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

@[legal_model] structure PassengerCooperationFacts where
  /-- 船舶遇险。 -/
  vesselInDistress : FactStatus
  /-- 乘客服从船长指挥，配合采取相关应急措施。 -/
  passengersObeyCaptainAndCooperateWithEmergencyMeasures : FactStatus
  /-- 乘客有权获知必要的险情信息。 -/
  passengersRightToKnowNecessaryDistressInformation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74PassengerCooperation :
    LegalModel (PassengerCooperationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "船舶遇险 ∧ 乘客服从指挥配合应急 ∧ 乘客有权获知必要险情信息的，第74条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第74条第2款三要件：遇险、乘客配合义务与知情权的认定由外部事实或有权解释核定。"
     externalFacts := ["是否船舶遇险，是否乘客服从船长指挥并配合应急措施，是否乘客有权获知必要险情信息。"] },
   fun f =>
     (f.vesselInDistress.and
        f.passengersObeyCaptainAndCooperateWithEmergencyMeasures).and
        f.passengersRightToKnowNecessaryDistressInformation⟩

theorem art74_passenger_cooperation_iff (f : PassengerCooperationFacts) :
    art74PassengerCooperation.expected f = .established ↔
      (f.vesselInDistress = .established ∧
        f.passengersObeyCaptainAndCooperateWithEmergencyMeasures = .established ∧
        f.passengersRightToKnowNecessaryDistressInformation = .established) := by
  unfold art74PassengerCooperation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art74_passenger_cooperation_negated_iff (f : PassengerCooperationFacts) :
    art74PassengerCooperation.expected f = .negated ↔
      (f.vesselInDistress = .negated ∨
        f.passengersObeyCaptainAndCooperateWithEmergencyMeasures = .negated ∨
        f.passengersRightToKnowNecessaryDistressInformation = .negated) := by
  unfold art74PassengerCooperation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art74_passenger_cooperation_edges :
    art74PassengerCooperation.expected ⟨.established, .established, .established⟩ = .established ∧
    art74PassengerCooperation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art74PassengerCooperation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CaptainAbandonShipFacts where
  /-- 船长决定弃船。 -/
  captainDecidesToAbandonShip : FactStatus
  /-- 组织乘客、船员依次离船。 -/
  organizesPassengersAndCrewToLeaveInOrder : FactStatus
  /-- 尽力抢救法定航行资料。 -/
  rescuesStatutoryNavigationDocuments : FactStatus
  /-- 船长应当最后离船。 -/
  captainLeavesLast : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art74CaptainAbandonShip :
    LegalModel (CaptainAbandonShipFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "船长决定弃船 ∧ 组织乘客船员依次离船 ∧ 尽力抢救法定航行资料 ∧ 船长最后离船的，第74条第3款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第74条第3款四要件：弃船决定、组织离船、抢救资料与船长最后离船的认定由外部事实或有权解释核定。"
     externalFacts := ["是否船长决定弃船，是否组织乘客船员依次离船，是否尽力抢救法定航行资料，是否船长最后离船。"] },
   fun f =>
     ((f.captainDecidesToAbandonShip.and
        f.organizesPassengersAndCrewToLeaveInOrder).and
        f.rescuesStatutoryNavigationDocuments).and
        f.captainLeavesLast⟩

theorem art74_captain_abandon_ship_iff (f : CaptainAbandonShipFacts) :
    art74CaptainAbandonShip.expected f = .established ↔
      (f.captainDecidesToAbandonShip = .established ∧
        f.organizesPassengersAndCrewToLeaveInOrder = .established ∧
        f.rescuesStatutoryNavigationDocuments = .established ∧
        f.captainLeavesLast = .established) := by
  unfold art74CaptainAbandonShip
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art74_captain_abandon_ship_negated_iff (f : CaptainAbandonShipFacts) :
    art74CaptainAbandonShip.expected f = .negated ↔
      (f.captainDecidesToAbandonShip = .negated ∨
        f.organizesPassengersAndCrewToLeaveInOrder = .negated ∨
        f.rescuesStatutoryNavigationDocuments = .negated ∨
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

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art74OwnerPreventLoss.reading.source.provision.article.base,
        art74OwnerPreventLoss.reading.source.provision.paragraph),
     (art74PassengerCooperation.reading.source.provision.article.base,
        art74PassengerCooperation.reading.source.provision.paragraph),
     (art74CaptainAbandonShip.reading.source.provision.article.base,
        art74CaptainAbandonShip.reading.source.provision.paragraph)] =
      [(74, "1"), (74, "2"), (74, "3")] := rfl

end CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties
