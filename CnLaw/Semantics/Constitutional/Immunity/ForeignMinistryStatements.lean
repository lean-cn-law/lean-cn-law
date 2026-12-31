import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第十九条：外交部证明文件与意见

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第十九条：

中华人民共和国外交部就以下有关国家行为的事实问题出具的证明文件，中华人民共和国的法院应当采信：
（一）案件中的相关国家是否构成本法第二条第一项中的外国主权国家；
（二）本法第十七条规定的外交照会是否送达以及何时送达；
（三）其他有关国家行为的事实问题。

对于前款以外其他涉及外交事务等重大国家利益的问题，中华人民共和国外交部可以向中华人民共和国的法院出具意见。

本模块分两款核验第19条：
- 第1款：外交部就第19条列举国家行为事实问题出具证明文件 ∧ 中国法院应当采信。
- 第2款：前款以外其他涉及外交事务等重大国家利益的问题 ∧ 外交部可以向中国法院出具意见。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 19, "1"⟩
  quotation := "中华人民共和国外交部就以下有关国家行为的事实问题出具的证明文件，中华人民共和国的法院应当采信：\n（一）案件中的相关国家是否构成本法第二条第一项中的外国主权国家；\n（二）本法第十七条规定的外交照会是否送达以及何时送达；\n（三）其他有关国家行为的事实问题。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 19, "2"⟩
  quotation := "对于前款以外其他涉及外交事务等重大国家利益的问题，中华人民共和国外交部可以向中华人民共和国的法院出具意见。"

@[legal_model] structure MfaCertificateFacts where
  /-- 中华人民共和国外交部就第19条列举国家行为事实问题出具证明文件。 -/
  mfaIssuesCertificateOnListedStateActFactQuestions : FactStatus
  /-- 中华人民共和国的法院应当采信。 -/
  courtShallAdmitCertificate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19MfaCertificate :
    LegalModel (MfaCertificateFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "外交部就列举国家行为事实问题出具证明文件 ∧ 法院应当采信的，第19条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条第1款两要件：外交部证明文件与采信义务的认定由外部事实或有权解释核定；第（一）至（三）项为列举事实问题范围。"
     externalFacts := ["是否外交部就案件相关国家是否为外国主权国家、第17条外交照会是否送达及何时送达、其他有关国家行为事实问题出具证明文件，是否法院应当采信。"] },
   fun f =>
     f.mfaIssuesCertificateOnListedStateActFactQuestions.and
       f.courtShallAdmitCertificate⟩

theorem art19_mfa_certificate_iff (f : MfaCertificateFacts) :
    art19MfaCertificate.expected f = .established ↔
      (f.mfaIssuesCertificateOnListedStateActFactQuestions = .established ∧
        f.courtShallAdmitCertificate = .established) := by
  unfold art19MfaCertificate
  simp only [FactStatus.and_eq_established_iff]

theorem art19_mfa_certificate_negated_iff (f : MfaCertificateFacts) :
    art19MfaCertificate.expected f = .negated ↔
      (f.mfaIssuesCertificateOnListedStateActFactQuestions = .negated ∨
        f.courtShallAdmitCertificate = .negated) := by
  unfold art19MfaCertificate
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_mfa_certificate_edges :
    art19MfaCertificate.expected ⟨.established, .established⟩ = .established ∧
    art19MfaCertificate.expected ⟨.negated, .established⟩ = .negated ∧
    art19MfaCertificate.expected ⟨.established, .negated⟩ = .negated ∧
    art19MfaCertificate.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure MfaOpinionFacts where
  /-- 前款以外其他涉及外交事务等重大国家利益的问题。 -/
  otherMattersInvolvingDiplomaticAffairsOrMajorNationalInterests : FactStatus
  /-- 中华人民共和国外交部可以向中华人民共和国的法院出具意见。 -/
  mfaMayIssueOpinionToCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19MfaOpinion :
    LegalModel (MfaOpinionFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "前款以外其他涉及外交事务等重大国家利益问题 ∧ 外交部可以向法院出具意见的，第19条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条第2款两要件：重大国家利益问题与外交部意见的认定由外部事实或有权解释核定；“可以”作为裁量意见入参。"
     externalFacts := ["是否前款以外其他涉及外交事务等重大国家利益的问题，是否外交部可以向法院出具意见。"] },
   fun f =>
     f.otherMattersInvolvingDiplomaticAffairsOrMajorNationalInterests.and
       f.mfaMayIssueOpinionToCourt⟩

theorem art19_mfa_opinion_iff (f : MfaOpinionFacts) :
    art19MfaOpinion.expected f = .established ↔
      (f.otherMattersInvolvingDiplomaticAffairsOrMajorNationalInterests = .established ∧
        f.mfaMayIssueOpinionToCourt = .established) := by
  unfold art19MfaOpinion
  simp only [FactStatus.and_eq_established_iff]

theorem art19_mfa_opinion_negated_iff (f : MfaOpinionFacts) :
    art19MfaOpinion.expected f = .negated ↔
      (f.otherMattersInvolvingDiplomaticAffairsOrMajorNationalInterests = .negated ∨
        f.mfaMayIssueOpinionToCourt = .negated) := by
  unfold art19MfaOpinion
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_mfa_opinion_edges :
    art19MfaOpinion.expected ⟨.established, .established⟩ = .established ∧
    art19MfaOpinion.expected ⟨.negated, .established⟩ = .negated ∧
    art19MfaOpinion.expected ⟨.established, .negated⟩ = .negated ∧
    art19MfaOpinion.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19MfaCertificate.reading.source.provision.article.base,
        art19MfaCertificate.reading.source.provision.paragraph),
     (art19MfaOpinion.reading.source.provision.article.base,
        art19MfaOpinion.reading.source.provision.paragraph)] =
      [(19, "1"), (19, "2")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements
