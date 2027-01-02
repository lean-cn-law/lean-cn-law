import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第二十二条：证书有效期内完整准确及依赖方可证实了解

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第二十二条：

电子认证服务提供者应当保证电子签名认证证书内容在有效期内完整、准确，并保证电子签名依赖方能够证实或者了解电子签名认证证书所载内容及其他有关事项。

本模块核验第22条：保证证书内容在有效期内完整准确 ∧ 保证依赖方能够证实或了解证书内容及其他有关事项 → 第22条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess

open CnLaw CnLaw.Organization

@[legal_model] structure ValidityAndAccessFacts where
  /-- 保证电子签名认证证书内容在有效期内完整、准确。 -/
  guaranteesCertificateContentCompleteAndAccurateDuringValidityPeriod : FactStatus
  /-- 保证电子签名依赖方能够证实或者了解电子签名认证证书所载内容及其他有关事项。 -/
  guaranteesRelyingPartyCanVerifyOrUnderstandCertificateContentAndOtherMatters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22ValidityAndRelyingPartyAccess :
    LegalModel (ValidityAndAccessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 22 "1"
       "电子认证服务提供者应当保证电子签名认证证书内容在有效期内完整、准确，并保证电子签名依赖方能够证实或者了解电子签名认证证书所载内容及其他有关事项。"
     methods := [.literal]
     conclusion := "保证证书内容有效期内完整准确 ∧ 保证依赖方能够证实或了解证书内容及其他有关事项的，第22条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第22条两要件：有效期内完整准确及依赖方可证实了解的认定由外部事实或有权解释核定。"
     externalFacts := ["电子认证服务提供者是否保证电子签名认证证书内容在有效期内完整、准确", "是否保证电子签名依赖方能够证实或者了解电子签名认证证书所载内容及其他有关事项"] },
   fun f =>
     f.guaranteesCertificateContentCompleteAndAccurateDuringValidityPeriod.and
       f.guaranteesRelyingPartyCanVerifyOrUnderstandCertificateContentAndOtherMatters⟩

theorem art22_validity_and_relying_party_access_iff (f : ValidityAndAccessFacts) :
    art22ValidityAndRelyingPartyAccess.expected f = .established ↔
      (f.guaranteesCertificateContentCompleteAndAccurateDuringValidityPeriod = .established ∧
        f.guaranteesRelyingPartyCanVerifyOrUnderstandCertificateContentAndOtherMatters = .established) := by
  unfold art22ValidityAndRelyingPartyAccess
  simp only [FactStatus.and_eq_established_iff]

theorem art22_validity_and_relying_party_access_negated_iff (f : ValidityAndAccessFacts) :
    art22ValidityAndRelyingPartyAccess.expected f = .negated ↔
      (f.guaranteesCertificateContentCompleteAndAccurateDuringValidityPeriod = .negated ∨
        f.guaranteesRelyingPartyCanVerifyOrUnderstandCertificateContentAndOtherMatters = .negated) := by
  unfold art22ValidityAndRelyingPartyAccess
  simp only [FactStatus.and_eq_negated_iff]

theorem art22_validity_and_relying_party_access_edges :
    art22ValidityAndRelyingPartyAccess.expected ⟨.established, .established⟩ = .established ∧
    art22ValidityAndRelyingPartyAccess.expected ⟨.negated, .established⟩ = .negated ∧
    art22ValidityAndRelyingPartyAccess.expected ⟨.established, .negated⟩ = .negated ∧
    art22ValidityAndRelyingPartyAccess.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22ValidityAndRelyingPartyAccess.reading.source.provision.article.base,
        art22ValidityAndRelyingPartyAccess.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess
