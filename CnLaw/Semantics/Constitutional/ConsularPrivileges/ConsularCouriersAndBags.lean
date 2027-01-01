import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第十一条：领事信使、临时信使与机长船长转递领事邮袋

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第十一条：

领事信使必须是具有派遣国国籍的人，并且不得是在中国永久居留的。领事信使必须持有派遣国主管机关出具的信使证明书。领事信使人身不受侵犯，不受逮捕或者拘留。

临时领事信使必须持有派遣国主管机关出具的临时信使证明书，在其负责携带领事邮袋期间享有与领事信使同等的豁免。

商业飞机机长或者商业船舶船长受委托可以转递领事邮袋，但机长或者船长必须持有委托国官方证明文件，注明所携带的领事邮袋件数。机长或者船长不得视为领事信使。经与中国地方人民政府主管机关商定，领馆可以派领馆成员与机长或者船长接交领事邮袋。

本模块分款及分句核验第11条：
- 第1款第一句：领事信使具有派遣国国籍 ∧ 非在中国永久居留 → 要求成立。
- 第1款第二句：持有派遣国主管机关信使证明书 → 要求成立。
- 第1款第三句：领事信使人身不受侵犯，不受逮捕或者拘留 → 要求成立。
- 第2款：临时信使证明书 ∧ 负责携带领事邮袋期间 ∧ 享有与领事信使同等豁免 → 第2款要求成立。
- 第3款第一句：机长或船长受委托转递领事邮袋 ∧ 持有注明件数的委托国官方证明文件 → 第1句要求成立。
- 第3款第二句：机长或船长不得视为领事信使 → 第2句要求成立。
- 第3款第三句：经中国地方人民政府主管机关商定 ∧ 领馆派领馆成员与机长或船长接交领事邮袋 → 第3句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 11, "1"⟩
  quotation := "领事信使必须是具有派遣国国籍的人，并且不得是在中国永久居留的。领事信使必须持有派遣国主管机关出具的信使证明书。领事信使人身不受侵犯，不受逮捕或者拘留。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 11, "2"⟩
  quotation := "临时领事信使必须持有派遣国主管机关出具的临时信使证明书，在其负责携带领事邮袋期间享有与领事信使同等的豁免。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 11, "3"⟩
  quotation := "商业飞机机长或者商业船舶船长受委托可以转递领事邮袋，但机长或者船长必须持有委托国官方证明文件，注明所携带的领事邮袋件数。机长或者船长不得视为领事信使。经与中国地方人民政府主管机关商定，领馆可以派领馆成员与机长或者船长接交领事邮袋。"

@[legal_model] structure CourierNationalityFacts where
  /-- 领事信使是具有派遣国国籍的人。 -/
  consularCourierIsSendingStateNational : FactStatus
  /-- 领事信使不是在中国永久居留的。 -/
  consularCourierNotPermanentlyResidentInChina : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CourierNationality :
    LegalModel (CourierNationalityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领事信使具有派遣国国籍 ∧ 不在中国永久居留的，第11条第1款第一句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条第1款第一句两要件：国籍与永久居留的认定由外部事实或有权解释核定。"
     externalFacts := ["领事信使是否具有派遣国国籍，是否在中国永久居留。"] },
   fun f =>
     f.consularCourierIsSendingStateNational.and
       f.consularCourierNotPermanentlyResidentInChina⟩

theorem art11_courier_nationality_iff (f : CourierNationalityFacts) :
    art11CourierNationality.expected f = .established ↔
      (f.consularCourierIsSendingStateNational = .established ∧
        f.consularCourierNotPermanentlyResidentInChina = .established) := by
  unfold art11CourierNationality
  simp only [FactStatus.and_eq_established_iff]

theorem art11_courier_nationality_negated_iff (f : CourierNationalityFacts) :
    art11CourierNationality.expected f = .negated ↔
      (f.consularCourierIsSendingStateNational = .negated ∨
        f.consularCourierNotPermanentlyResidentInChina = .negated) := by
  unfold art11CourierNationality
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_courier_nationality_edges :
    art11CourierNationality.expected ⟨.established, .established⟩ = .established ∧
    art11CourierNationality.expected ⟨.negated, .established⟩ = .negated ∧
    art11CourierNationality.expected ⟨.established, .negated⟩ = .negated ∧
    art11CourierNationality.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CourierCertificateFacts where
  /-- 领事信使持有派遣国主管机关出具的信使证明书。 -/
  courierHoldsCertificateFromSendingStateAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CourierCertificate :
    LegalModel (CourierCertificateFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领事信使持有派遣国主管机关信使证明书的，第11条第1款第二句要求成立；否则不成立。"
     scopeNote := "只核第11条第1款第二句：信使证明书的认定由外部事实或有权解释核定。"
     externalFacts := ["领事信使是否持有派遣国主管机关出具的信使证明书。"] },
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
  /-- 领事信使人身不受侵犯，不受逮捕或者拘留。 -/
  courierInviolableAndNotSubjectToArrestOrDetention : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CourierInviolability :
    LegalModel (CourierInviolabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领事信使人身不受侵犯且不受逮捕或者拘留的，第11条第1款第三句要求成立；否则不成立。"
     scopeNote := "只核第11条第1款第三句：人身不受侵犯及不受逮捕拘留的认定由外部事实或有权解释核定。"
     externalFacts := ["领事信使人身是否不受侵犯，是否不受逮捕或者拘留。"] },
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
  /-- 临时领事信使持有派遣国主管机关出具的临时信使证明书。 -/
  temporaryCourierHoldsCertificate : FactStatus
  /-- 在其负责携带领事邮袋期间。 -/
  whileResponsibleForCarryingConsularBag : FactStatus
  /-- 享有与领事信使同等的豁免。 -/
  enjoysSameImmunityAsConsularCourier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11TemporaryCourierImmunity :
    LegalModel (TemporaryCourierImmunityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "临时领事信使持有临时信使证明书 ∧ 其负责携带领事邮袋期间 ∧ 享有与领事信使同等豁免的，第11条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条第2款三要件：临时信使证明书、携带期间与同等豁免的认定由外部事实或有权解释核定。"
     externalFacts := ["临时领事信使是否持有派遣国主管机关出具的临时信使证明书，是否在其负责携带领事邮袋期间，是否享有与领事信使同等的豁免。"] },
   fun f =>
     (f.temporaryCourierHoldsCertificate.and
        f.whileResponsibleForCarryingConsularBag).and
        f.enjoysSameImmunityAsConsularCourier⟩

theorem art11_temporary_courier_immunity_iff (f : TemporaryCourierImmunityFacts) :
    art11TemporaryCourierImmunity.expected f = .established ↔
      (f.temporaryCourierHoldsCertificate = .established ∧
        f.whileResponsibleForCarryingConsularBag = .established ∧
        f.enjoysSameImmunityAsConsularCourier = .established) := by
  unfold art11TemporaryCourierImmunity
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_temporary_courier_immunity_negated_iff (f : TemporaryCourierImmunityFacts) :
    art11TemporaryCourierImmunity.expected f = .negated ↔
      (f.temporaryCourierHoldsCertificate = .negated ∨
        f.whileResponsibleForCarryingConsularBag = .negated ∨
        f.enjoysSameImmunityAsConsularCourier = .negated) := by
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
  /-- 商业飞机机长或者商业船舶船长受委托转递领事邮袋。 -/
  captainOrMasterEntrustedToTransmitConsularBag : FactStatus
  /-- 持有委托国官方证明文件，注明所携带的领事邮袋件数。 -/
  holdsOfficialCertificateStatingBagCount : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CaptainTransmission :
    LegalModel (CaptainTransmissionFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "商业飞机机长或商业船舶船长受委托转递领事邮袋 ∧ 持有注明领事邮袋件数的委托国官方证明文件的，第11条第3款第一句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条第3款第一句两要件：委托转递与证明文件注明的认定由外部事实或有权解释核定。"
     externalFacts := ["商业飞机机长或商业船舶船长是否受委托转递领事邮袋，是否持有委托国官方证明文件并注明所携带的领事邮袋件数。"] },
   fun f =>
     f.captainOrMasterEntrustedToTransmitConsularBag.and
       f.holdsOfficialCertificateStatingBagCount⟩

theorem art11_captain_transmission_iff (f : CaptainTransmissionFacts) :
    art11CaptainTransmission.expected f = .established ↔
      (f.captainOrMasterEntrustedToTransmitConsularBag = .established ∧
        f.holdsOfficialCertificateStatingBagCount = .established) := by
  unfold art11CaptainTransmission
  simp only [FactStatus.and_eq_established_iff]

theorem art11_captain_transmission_negated_iff (f : CaptainTransmissionFacts) :
    art11CaptainTransmission.expected f = .negated ↔
      (f.captainOrMasterEntrustedToTransmitConsularBag = .negated ∨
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
  /-- 机长或者船长不得视为领事信使。 -/
  captainOrMasterNotRegardedAsConsularCourier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11CaptainNotCourier :
    LegalModel (CaptainNotCourierFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "机长或者船长不得视为领事信使的，第11条第3款第二句要求成立；否则不成立。"
     scopeNote := "只核第11条第3款第二句：机长或船长法律地位的认定由外部事实或有权解释核定。"
     externalFacts := ["机长或者船长是否不得视为领事信使。"] },
   fun f => f.captainOrMasterNotRegardedAsConsularCourier⟩

theorem art11_captain_not_courier_iff (f : CaptainNotCourierFacts) :
    art11CaptainNotCourier.expected f = .established ↔
      f.captainOrMasterNotRegardedAsConsularCourier = .established := by
  unfold art11CaptainNotCourier
  rfl

theorem art11_captain_not_courier_negated_iff (f : CaptainNotCourierFacts) :
    art11CaptainNotCourier.expected f = .negated ↔
      f.captainOrMasterNotRegardedAsConsularCourier = .negated := by
  unfold art11CaptainNotCourier
  rfl

theorem art11_captain_not_courier_edges :
    art11CaptainNotCourier.expected ⟨.established⟩ = .established ∧
    art11CaptainNotCourier.expected ⟨.negated⟩ = .negated ∧
    art11CaptainNotCourier.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ConsularPostReceivesBagFacts where
  /-- 经与中国地方人民政府主管机关商定。 -/
  agreedWithLocalPRCGovernmentCompetentAuthority : FactStatus
  /-- 领馆派领馆成员与机长或者船长接交领事邮袋。 -/
  consularPostSendsMemberToReceiveAndHandOverBag : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11ConsularPostReceivesBag :
    LegalModel (ConsularPostReceivesBagFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "经与中国地方人民政府主管机关商定 ∧ 领馆派领馆成员与机长或船长接交领事邮袋的，第11条第3款第三句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第11条第3款第三句两要件：与地方人民政府主管机关商定及领馆派员接交的认定由外部事实或有权解释核定；“可以”为裁量性规范。"
     externalFacts := ["是否经与中国地方人民政府主管机关商定，领馆是否派领馆成员与机长或者船长接交领事邮袋。"] },
   fun f =>
     f.agreedWithLocalPRCGovernmentCompetentAuthority.and
       f.consularPostSendsMemberToReceiveAndHandOverBag⟩

theorem art11_consular_post_receives_bag_iff (f : ConsularPostReceivesBagFacts) :
    art11ConsularPostReceivesBag.expected f = .established ↔
      (f.agreedWithLocalPRCGovernmentCompetentAuthority = .established ∧
        f.consularPostSendsMemberToReceiveAndHandOverBag = .established) := by
  unfold art11ConsularPostReceivesBag
  simp only [FactStatus.and_eq_established_iff]

theorem art11_consular_post_receives_bag_negated_iff (f : ConsularPostReceivesBagFacts) :
    art11ConsularPostReceivesBag.expected f = .negated ↔
      (f.agreedWithLocalPRCGovernmentCompetentAuthority = .negated ∨
        f.consularPostSendsMemberToReceiveAndHandOverBag = .negated) := by
  unfold art11ConsularPostReceivesBag
  simp only [FactStatus.and_eq_negated_iff]

theorem art11_consular_post_receives_bag_edges :
    art11ConsularPostReceivesBag.expected ⟨.established, .established⟩ = .established ∧
    art11ConsularPostReceivesBag.expected ⟨.negated, .established⟩ = .negated ∧
    art11ConsularPostReceivesBag.expected ⟨.established, .negated⟩ = .negated ∧
    art11ConsularPostReceivesBag.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11CourierNationality.reading.source.provision.article.base,
        art11CourierNationality.reading.source.provision.paragraph),
     (art11CourierCertificate.reading.source.provision.article.base,
        art11CourierCertificate.reading.source.provision.paragraph),
     (art11CourierInviolability.reading.source.provision.article.base,
        art11CourierInviolability.reading.source.provision.paragraph),
     (art11TemporaryCourierImmunity.reading.source.provision.article.base,
        art11TemporaryCourierImmunity.reading.source.provision.paragraph),
     (art11CaptainTransmission.reading.source.provision.article.base,
        art11CaptainTransmission.reading.source.provision.paragraph),
     (art11CaptainNotCourier.reading.source.provision.article.base,
        art11CaptainNotCourier.reading.source.provision.paragraph),
     (art11ConsularPostReceivesBag.reading.source.provision.article.base,
        art11ConsularPostReceivesBag.reading.source.provision.paragraph)] =
      [(11, "1"), (11, "1"), (11, "1"), (11, "2"), (11, "3"), (11, "3"), (11, "3")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags
