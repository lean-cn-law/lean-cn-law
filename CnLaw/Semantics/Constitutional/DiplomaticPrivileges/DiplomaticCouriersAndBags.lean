import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第十一条：外交信使、临时信使与机长转递外交邮袋

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第十一条：

外交信使必须持有派遣国主管机关出具的信使证明书。外交信使人身不受侵犯，不受逮捕或者拘留。

临时外交信使必须持有派遣国主管机关出具的临时信使证明书，在其负责携带外交邮袋期间，享有与外交信使同等的豁免。

商业飞机机长受委托可以转递外交邮袋，但机长必须持有委托国官方证明文件，注明所携带的外交邮袋件数。机长不得视为外交信使。使馆应当派使馆人员向机长接交外交邮袋。

本模块分款及分句核验第11条：
- 第1款第一句：外交信使持有派遣国主管机关信使证明书 → 证明书要求成立。
- 第1款第二句：外交信使人身不受侵犯，不受逮捕或者拘留 → 不可侵犯要求成立。
- 第2款：临时外交信使持有临时信使证明书 ∧ 其负责携带外交邮袋期间 ∧ 享有与外交信使同等豁免 → 第2款要求成立。
- 第3款第一句：机长受委托转递外交邮袋 ∧ 持有注明外交邮袋件数的委托国官方证明文件 → 转递要求成立。
- 第3款第二句：机长不得视为外交信使 → 第2句要求成立。
- 第3款第三句：使馆派使馆人员向机长接交外交邮袋 → 第3句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 11, "1"⟩
  quotation := "外交信使必须持有派遣国主管机关出具的信使证明书。外交信使人身不受侵犯，不受逮捕或者拘留。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 11, "2"⟩
  quotation := "临时外交信使必须持有派遣国主管机关出具的临时信使证明书，在其负责携带外交邮袋期间，享有与外交信使同等的豁免。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 11, "3"⟩
  quotation := "商业飞机机长受委托可以转递外交邮袋，但机长必须持有委托国官方证明文件，注明所携带的外交邮袋件数。机长不得视为外交信使。使馆应当派使馆人员向机长接交外交邮袋。"

@[legal_model] structure CourierCertificateFacts where
  /-- 外交信使持有派遣国主管机关出具的信使证明书。 -/
  courierHoldsCertificateFromSendingStateAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CourierCertificate :
    LegalModel (CourierCertificateFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "外交信使持有派遣国主管机关出具的信使证明书的，第11条第1款第一句要求成立；否则不成立。"
     scopeNote := "只核第11条第1款第一句：信使身份与证明书的认定由外部事实或有权解释核定。"
     externalFacts := ["外交信使是否持有派遣国主管机关出具的信使证明书。"] },
   fun f => f.courierHoldsCertificateFromSendingStateAuthority⟩

theorem art11_courier_certificate_iff (f : CourierCertificateFacts) :
    art11CourierCertificate.expected f = .established ↔
      f.courierHoldsCertificateFromSendingStateAuthority = .established := by
  unfold art11CourierCertificate
  rfl

theorem art11_courier_certificate_negated_iff (f : CourierCertificateFacts) :
    art11CourierCertificate.expected f = .negated ↔
      f.courierHoldsCertificateFromSendingStateAuthority = .negated := by
  unfold art11CourierCertificate
  rfl

theorem art11_courier_certificate_edges :
    art11CourierCertificate.expected ⟨.established⟩ = .established ∧
    art11CourierCertificate.expected ⟨.negated⟩ = .negated ∧
    art11CourierCertificate.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure CourierInviolabilityFacts where
  /-- 外交信使人身不受侵犯，不受逮捕或者拘留。 -/
  courierInviolableAndNotSubjectToArrestOrDetention : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CourierInviolability :
    LegalModel (CourierInviolabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "外交信使人身不受侵犯且不受逮捕或者拘留的，第11条第1款第二句要求成立；否则不成立。"
     scopeNote := "只核第11条第1款第二句：人身不受侵犯及不受逮捕拘留的认定由外部事实或有权解释核定。"
     externalFacts := ["外交信使人身是否不受侵犯，是否不受逮捕或者拘留。"] },
   fun f => f.courierInviolableAndNotSubjectToArrestOrDetention⟩

theorem art11_courier_inviolability_iff (f : CourierInviolabilityFacts) :
    art11CourierInviolability.expected f = .established ↔
      f.courierInviolableAndNotSubjectToArrestOrDetention = .established := by
  unfold art11CourierInviolability
  rfl

theorem art11_courier_inviolability_negated_iff (f : CourierInviolabilityFacts) :
    art11CourierInviolability.expected f = .negated ↔
      f.courierInviolableAndNotSubjectToArrestOrDetention = .negated := by
  unfold art11CourierInviolability
  rfl

theorem art11_courier_inviolability_edges :
    art11CourierInviolability.expected ⟨.established⟩ = .established ∧
    art11CourierInviolability.expected ⟨.negated⟩ = .negated ∧
    art11CourierInviolability.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure TemporaryCourierImmunityFacts where
  /-- 临时外交信使持有派遣国主管机关出具的临时信使证明书。 -/
  temporaryCourierHoldsCertificate : FactStatus
  /-- 在其负责携带外交邮袋期间。 -/
  whileResponsibleForCarryingDiplomaticBag : FactStatus
  /-- 享有与外交信使同等的豁免。 -/
  enjoysSameImmunityAsDiplomaticCourier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11TemporaryCourierImmunity :
    LegalModel (TemporaryCourierImmunityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "临时外交信使持有临时信使证明书 ∧ 其负责携带外交邮袋期间 ∧ 享有与外交信使同等豁免的，第11条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条第2款三要件：临时信使证明书、携带期间与同等豁免的认定由外部事实或有权解释核定。"
     externalFacts := ["临时外交信使是否持有派遣国主管机关出具的临时信使证明书，是否在其负责携带外交邮袋期间，是否享有与外交信使同等的豁免。"] },
   fun f =>
     (f.temporaryCourierHoldsCertificate.and
        f.whileResponsibleForCarryingDiplomaticBag).and
        f.enjoysSameImmunityAsDiplomaticCourier⟩

theorem art11_temporary_courier_immunity_iff (f : TemporaryCourierImmunityFacts) :
    art11TemporaryCourierImmunity.expected f = .established ↔
      (f.temporaryCourierHoldsCertificate = .established ∧
        f.whileResponsibleForCarryingDiplomaticBag = .established ∧
        f.enjoysSameImmunityAsDiplomaticCourier = .established) := by
  unfold art11TemporaryCourierImmunity
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_temporary_courier_immunity_negated_iff (f : TemporaryCourierImmunityFacts) :
    art11TemporaryCourierImmunity.expected f = .negated ↔
      (f.temporaryCourierHoldsCertificate = .negated ∨
        f.whileResponsibleForCarryingDiplomaticBag = .negated ∨
        f.enjoysSameImmunityAsDiplomaticCourier = .negated) := by
  unfold art11TemporaryCourierImmunity
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_temporary_courier_immunity_edges :
    art11TemporaryCourierImmunity.expected ⟨.established, .established, .established⟩ = .established ∧
    art11TemporaryCourierImmunity.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11TemporaryCourierImmunity.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11TemporaryCourierImmunity.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11TemporaryCourierImmunity.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CaptainTransmissionFacts where
  /-- 商业飞机机长受委托转递外交邮袋。 -/
  captainEntrustedToTransmitDiplomaticBag : FactStatus
  /-- 机长持有委托国官方证明文件，注明所携带的外交邮袋件数。 -/
  holdsOfficialCertificateStatingBagCount : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CaptainTransmission :
    LegalModel (CaptainTransmissionFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "商业飞机机长受委托转递外交邮袋 ∧ 持有注明外交邮袋件数的委托国官方证明文件的，第11条第3款第一句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条第3款第一句两要件：委托转递与证明文件注明的认定由外部事实或有权解释核定。"
     externalFacts := ["商业飞机机长是否受委托转递外交邮袋，是否持有委托国官方证明文件并注明所携带的外交邮袋件数。"] },
   fun f =>
     f.captainEntrustedToTransmitDiplomaticBag.and
       f.holdsOfficialCertificateStatingBagCount⟩

theorem art11_captain_transmission_iff (f : CaptainTransmissionFacts) :
    art11CaptainTransmission.expected f = .established ↔
      (f.captainEntrustedToTransmitDiplomaticBag = .established ∧
        f.holdsOfficialCertificateStatingBagCount = .established) := by
  unfold art11CaptainTransmission
  simp only [FactStatus.and_eq_established_iff]

theorem art11_captain_transmission_negated_iff (f : CaptainTransmissionFacts) :
    art11CaptainTransmission.expected f = .negated ↔
      (f.captainEntrustedToTransmitDiplomaticBag = .negated ∨
        f.holdsOfficialCertificateStatingBagCount = .negated) := by
  unfold art11CaptainTransmission
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_captain_transmission_edges :
    art11CaptainTransmission.expected ⟨.established, .established⟩ = .established ∧
    art11CaptainTransmission.expected ⟨.negated, .established⟩ = .negated ∧
    art11CaptainTransmission.expected ⟨.established, .negated⟩ = .negated ∧
    art11CaptainTransmission.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CaptainNotCourierFacts where
  /-- 机长不得视为外交信使。 -/
  captainNotRegardedAsDiplomaticCourier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CaptainNotCourier :
    LegalModel (CaptainNotCourierFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "机长不得视为外交信使的，第11条第3款第二句要求成立；否则不成立。"
     scopeNote := "只核第11条第3款第二句：机长不视为外交信使的认定由外部事实或有权解释核定。"
     externalFacts := ["机长是否不得视为外交信使。"] },
   fun f => f.captainNotRegardedAsDiplomaticCourier⟩

theorem art11_captain_not_courier_iff (f : CaptainNotCourierFacts) :
    art11CaptainNotCourier.expected f = .established ↔
      f.captainNotRegardedAsDiplomaticCourier = .established := by
  unfold art11CaptainNotCourier
  rfl

theorem art11_captain_not_courier_negated_iff (f : CaptainNotCourierFacts) :
    art11CaptainNotCourier.expected f = .negated ↔
      f.captainNotRegardedAsDiplomaticCourier = .negated := by
  unfold art11CaptainNotCourier
  rfl

theorem art11_captain_not_courier_edges :
    art11CaptainNotCourier.expected ⟨.established⟩ = .established ∧
    art11CaptainNotCourier.expected ⟨.negated⟩ = .negated ∧
    art11CaptainNotCourier.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure EmbassyReceivesBagFacts where
  /-- 使馆派使馆人员向机长接交外交邮袋。 -/
  embassySendsPersonnelToReceiveAndHandOverBag : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11EmbassyReceivesBag :
    LegalModel (EmbassyReceivesBagFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "使馆派使馆人员向机长接交外交邮袋的，第11条第3款第三句要求成立；否则不成立。"
     scopeNote := "只核第11条第3款第三句：使馆派员接交外交邮袋的认定由外部事实或有权解释核定。"
     externalFacts := ["使馆是否派使馆人员向机长接交外交邮袋。"] },
   fun f => f.embassySendsPersonnelToReceiveAndHandOverBag⟩

theorem art11_embassy_receives_bag_iff (f : EmbassyReceivesBagFacts) :
    art11EmbassyReceivesBag.expected f = .established ↔
      f.embassySendsPersonnelToReceiveAndHandOverBag = .established := by
  unfold art11EmbassyReceivesBag
  rfl

theorem art11_embassy_receives_bag_negated_iff (f : EmbassyReceivesBagFacts) :
    art11EmbassyReceivesBag.expected f = .negated ↔
      f.embassySendsPersonnelToReceiveAndHandOverBag = .negated := by
  unfold art11EmbassyReceivesBag
  rfl

theorem art11_embassy_receives_bag_edges :
    art11EmbassyReceivesBag.expected ⟨.established⟩ = .established ∧
    art11EmbassyReceivesBag.expected ⟨.negated⟩ = .negated ∧
    art11EmbassyReceivesBag.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11CourierCertificate.reading.source.provision.article.base,
        art11CourierCertificate.reading.source.provision.paragraph),
     (art11CourierInviolability.reading.source.provision.article.base,
        art11CourierInviolability.reading.source.provision.paragraph),
     (art11TemporaryCourierImmunity.reading.source.provision.article.base,
        art11TemporaryCourierImmunity.reading.source.provision.paragraph),
     (art11CaptainTransmission.reading.source.provision.article.base,
        art11CaptainTransmission.reading.source.provision.paragraph),
     (art11CaptainNotCourier.reading.source.provision.article.base,
        art11CaptainNotCourier.reading.source.provision.paragraph),
     (art11EmbassyReceivesBag.reading.source.provision.article.base,
        art11EmbassyReceivesBag.reading.source.provision.paragraph)] =
      [(11, "1"), (11, "1"), (11, "2"), (11, "3"), (11, "3"), (11, "3")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags
