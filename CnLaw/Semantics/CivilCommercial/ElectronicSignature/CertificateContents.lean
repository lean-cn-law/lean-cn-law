import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二十一条：电子签名认证证书准确无误及七项载明内容

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二十一条：

电子认证服务提供者签发的电子签名认证证书应当准确无误，并应当载明下列内容：

（一）电子认证服务提供者名称；

（二）证书持有人名称；

（三）证书序列号；

（四）证书有效期；

（五）证书持有人的电子签名验证数据；

（六）电子认证服务提供者的电子签名；

（七）国务院信息产业主管部门规定的其他内容。

本模块核验第21条：
- 证书应当准确无误 → 准确性要求成立。
- 载明第(一)至(七)项内容 → 七项载明要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents

open CnLaw CnLaw.Organization

@[legal_model] structure AccuracyFacts where
  /-- 电子认证服务提供者签发的电子签名认证证书准确无误。 -/
  certificateAccurateAndErrorFree : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CertificateAccuracy :
    LegalModel (AccuracyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 21 "1"
       "电子认证服务提供者签发的电子签名认证证书应当准确无误，并应当载明下列内容：\n（一）电子认证服务提供者名称；\n（二）证书持有人名称；\n（三）证书序列号；\n（四）证书有效期；\n（五）证书持有人的电子签名验证数据；\n（六）电子认证服务提供者的电子签名；\n（七）国务院信息产业主管部门规定的其他内容。"
     methods := [.literal]
     conclusion := "电子认证服务提供者签发的电子签名认证证书准确无误的，第21条准确性要求成立；否则不成立。"
     scopeNote := "只核第21条证书准确性：证书准确无误的认定由外部事实或有权解释核定。"
     externalFacts := ["电子认证服务提供者签发的电子签名认证证书是否准确无误"] },
   fun f => f.certificateAccurateAndErrorFree⟩

theorem art21_certificate_accuracy_iff (f : AccuracyFacts) :
    art21CertificateAccuracy.expected f = .established ↔
      f.certificateAccurateAndErrorFree = .established := by
  unfold art21CertificateAccuracy
  rfl

theorem art21_certificate_accuracy_negated_iff (f : AccuracyFacts) :
    art21CertificateAccuracy.expected f = .negated ↔
      f.certificateAccurateAndErrorFree = .negated := by
  unfold art21CertificateAccuracy
  rfl

theorem art21_certificate_accuracy_edges :
    art21CertificateAccuracy.expected ⟨.established⟩ = .established ∧
    art21CertificateAccuracy.expected ⟨.negated⟩ = .negated ∧
    art21CertificateAccuracy.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ContentsFacts where
  /-- 载明电子认证服务提供者名称。 -/
  statesProviderName : FactStatus
  /-- 载明证书持有人名称。 -/
  statesCertificateHolderName : FactStatus
  /-- 载明证书序列号。 -/
  statesCertificateSerialNumber : FactStatus
  /-- 载明证书有效期。 -/
  statesCertificateValidityPeriod : FactStatus
  /-- 载明证书持有人的电子签名验证数据。 -/
  statesHolderElectronicSignatureVerificationData : FactStatus
  /-- 载明电子认证服务提供者的电子签名。 -/
  statesProviderElectronicSignature : FactStatus
  /-- 载明国务院信息产业主管部门规定的其他内容。 -/
  statesOtherContentRequiredByDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CertificateContents :
    LegalModel (ContentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 21 "1"
       "电子认证服务提供者签发的电子签名认证证书应当准确无误，并应当载明下列内容：\n（一）电子认证服务提供者名称；\n（二）证书持有人名称；\n（三）证书序列号；\n（四）证书有效期；\n（五）证书持有人的电子签名验证数据；\n（六）电子认证服务提供者的电子签名；\n（七）国务院信息产业主管部门规定的其他内容。"
     methods := [.literal]
     conclusion := "证书载明第(一)至(七)项全部内容的，第21条内容要求成立；任一项未载明的不成立。"
     scopeNote := "只核第21条七项载明内容：各项内容的认定由外部事实或有权解释核定。"
     externalFacts := ["证书是否载明电子认证服务提供者名称", "证书是否载明证书持有人名称", "证书是否载明证书序列号", "证书是否载明证书有效期", "证书是否载明证书持有人的电子签名验证数据", "证书是否载明电子认证服务提供者的电子签名", "证书是否载明国务院信息产业主管部门规定的其他内容"] },
   fun f =>
     ((f.statesProviderName.and f.statesCertificateHolderName).and
        f.statesCertificateSerialNumber).and
        (((f.statesCertificateValidityPeriod.and
          f.statesHolderElectronicSignatureVerificationData).and
          f.statesProviderElectronicSignature).and
          f.statesOtherContentRequiredByDepartment)⟩

theorem art21_certificate_contents_iff (f : ContentsFacts) :
    art21CertificateContents.expected f = .established ↔
      (f.statesProviderName = .established ∧
        f.statesCertificateHolderName = .established ∧
        f.statesCertificateSerialNumber = .established ∧
        f.statesCertificateValidityPeriod = .established ∧
        f.statesHolderElectronicSignatureVerificationData = .established ∧
        f.statesProviderElectronicSignature = .established ∧
        f.statesOtherContentRequiredByDepartment = .established) := by
  unfold art21CertificateContents
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_certificate_contents_negated_iff (f : ContentsFacts) :
    art21CertificateContents.expected f = .negated ↔
      (f.statesProviderName = .negated ∨
        f.statesCertificateHolderName = .negated ∨
        f.statesCertificateSerialNumber = .negated ∨
        f.statesCertificateValidityPeriod = .negated ∨
        f.statesHolderElectronicSignatureVerificationData = .negated ∨
        f.statesProviderElectronicSignature = .negated ∨
        f.statesOtherContentRequiredByDepartment = .negated) := by
  unfold art21CertificateContents
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_certificate_contents_edges :
    art21CertificateContents.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art21CertificateContents.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art21CertificateContents.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art21CertificateContents.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21CertificateAccuracy.reading.source.provision.article.base,
        art21CertificateAccuracy.reading.source.provision.paragraph),
     (art21CertificateContents.reading.source.provision.article.base,
        art21CertificateContents.reading.source.provision.paragraph)] =
      [(21, "1"), (21, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents
