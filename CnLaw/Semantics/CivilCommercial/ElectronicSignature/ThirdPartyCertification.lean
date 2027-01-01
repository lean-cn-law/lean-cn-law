import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第十六条：电子签名第三方认证服务

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第十六条：

电子签名需要第三方认证的，由依法设立的电子认证服务提供者提供认证服务。

本模块核验第16条：电子签名需要第三方认证 → 由依法设立的电子认证服务提供者提供认证服务（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification

open CnLaw CnLaw.Organization

@[legal_model] structure ThirdPartyCertificationFacts where
  /-- 电子签名需要第三方认证。 -/
  electronicSignatureRequiresThirdPartyCertification : FactStatus
  /-- 由依法设立的电子认证服务提供者提供认证服务。 -/
  certificationProvidedByLawfullyEstablishedElectronicCertificationServiceProvider : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ThirdPartyCertification :
    LegalModel (ThirdPartyCertificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 16 "1"
       "电子签名需要第三方认证的，由依法设立的电子认证服务提供者提供认证服务。"
     methods := [.literal]
     conclusion := "电子签名不需要第三方认证 ∨ 由依法设立的电子认证服务提供者提供认证服务的，第16条要求成立；需要第三方认证而未由依法设立提供者提供的不成立。"
     scopeNote := "只核第16条条件式：是否需要第三方认证及依法设立电子认证服务提供者的认定由外部事实或有权解释核定。"
     externalFacts := ["电子签名是否需要第三方认证", "是否由依法设立的电子认证服务提供者提供认证服务"] },
   fun f =>
     f.electronicSignatureRequiresThirdPartyCertification.not.or
       f.certificationProvidedByLawfullyEstablishedElectronicCertificationServiceProvider⟩

theorem art16_third_party_certification_iff (f : ThirdPartyCertificationFacts) :
    art16ThirdPartyCertification.expected f = .established ↔
      (f.electronicSignatureRequiresThirdPartyCertification = .negated ∨
        f.certificationProvidedByLawfullyEstablishedElectronicCertificationServiceProvider = .established) := by
  unfold art16ThirdPartyCertification
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art16_third_party_certification_negated_iff (f : ThirdPartyCertificationFacts) :
    art16ThirdPartyCertification.expected f = .negated ↔
      (f.electronicSignatureRequiresThirdPartyCertification = .established ∧
        f.certificationProvidedByLawfullyEstablishedElectronicCertificationServiceProvider = .negated) := by
  unfold art16ThirdPartyCertification
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art16_third_party_certification_edges :
    art16ThirdPartyCertification.expected ⟨.negated, .negated⟩ = .established ∧
    art16ThirdPartyCertification.expected ⟨.established, .established⟩ = .established ∧
    art16ThirdPartyCertification.expected ⟨.established, .negated⟩ = .negated ∧
    art16ThirdPartyCertification.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16ThirdPartyCertification.reading.source.provision.article.base,
        art16ThirdPartyCertification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification
