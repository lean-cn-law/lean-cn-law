import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二十六条：境外电子认证服务提供者证书的同等法律效力

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二十六条：

经国务院信息产业主管部门根据有关协议或者对等原则核准后，中华人民共和国境外的电子认证服务提供者在境外签发的电子签名认证证书与依照本法设立的电子认证服务提供者签发的电子签名认证证书具有同等的法律效力。

本模块核验第26条：经国务院信息产业主管部门根据有关协议或者对等原则核准 → 境外电子认证服务提供者在境外签发的证书与境内依法设立提供者签发证书具有同等法律效力（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition

open CnLaw CnLaw.Organization

@[legal_model] structure OverseasCertificateRecognitionFacts where
  /-- 经国务院信息产业主管部门根据有关协议或者对等原则核准。 -/
  approvedByStateCouncilDepartmentPerAgreementOrReciprocity : FactStatus
  /-- 境外电子认证服务提供者在境外签发的证书与依照本法设立提供者签发的证书具有同等法律效力。 -/
  overseasCertificateHasSameLegalEffectAsDomesticCertificate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26OverseasCertificateRecognition :
    LegalModel (OverseasCertificateRecognitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 26 "1"
       "经国务院信息产业主管部门根据有关协议或者对等原则核准后，中华人民共和国境外的电子认证服务提供者在境外签发的电子签名认证证书与依照本法设立的电子认证服务提供者签发的电子签名认证证书具有同等的法律效力。"
     methods := [.literal]
     conclusion := "未经国务院信息产业主管部门根据协议或对等原则核准 ∨ 境外证书与境内依法设立提供者证书具有同等法律效力的，第26条要求成立；经核准而未赋予同等效力的不成立。"
     scopeNote := "只核第26条条件式：国务院信息产业主管部门根据协议或对等原则核准及境外证书同等法律效力的认定由外部事实或有权解释核定。"
     externalFacts := ["境外电子认证服务提供者在境外签发的证书是否经国务院信息产业主管部门根据有关协议或者对等原则核准", "境外证书是否与依照本法设立的电子认证服务提供者签发的证书具有同等法律效力"] },
   fun f =>
     f.approvedByStateCouncilDepartmentPerAgreementOrReciprocity.not.or
       f.overseasCertificateHasSameLegalEffectAsDomesticCertificate⟩

theorem art26_overseas_certificate_recognition_iff (f : OverseasCertificateRecognitionFacts) :
    art26OverseasCertificateRecognition.expected f = .established ↔
      (f.approvedByStateCouncilDepartmentPerAgreementOrReciprocity = .negated ∨
        f.overseasCertificateHasSameLegalEffectAsDomesticCertificate = .established) := by
  unfold art26OverseasCertificateRecognition
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art26_overseas_certificate_recognition_negated_iff (f : OverseasCertificateRecognitionFacts) :
    art26OverseasCertificateRecognition.expected f = .negated ↔
      (f.approvedByStateCouncilDepartmentPerAgreementOrReciprocity = .established ∧
        f.overseasCertificateHasSameLegalEffectAsDomesticCertificate = .negated) := by
  unfold art26OverseasCertificateRecognition
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art26_overseas_certificate_recognition_edges :
    art26OverseasCertificateRecognition.expected ⟨.negated, .negated⟩ = .established ∧
    art26OverseasCertificateRecognition.expected ⟨.established, .established⟩ = .established ∧
    art26OverseasCertificateRecognition.expected ⟨.established, .negated⟩ = .negated ∧
    art26OverseasCertificateRecognition.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26OverseasCertificateRecognition.reading.source.provision.article.base,
        art26OverseasCertificateRecognition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(26, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition
