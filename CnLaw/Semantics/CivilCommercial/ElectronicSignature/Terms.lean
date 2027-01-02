import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十四条：电子签名人、依赖方、认证证书、制作数据与验证数据的定义

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三十四条：

本法中下列用语的含义：

（一）电子签名人，是指持有电子签名制作数据并以本人身份或者以其所代表的人的名义实施电子签名的人；

（二）电子签名依赖方，是指基于对电子签名认证证书或者电子签名的信赖从事有关活动的人；

（三）电子签名认证证书，是指可证实电子签名人与电子签名制作数据有联系的数据电文或者其他电子记录；

（四）电子签名制作数据，是指在电子签名过程中使用的，将电子签名与电子签名人可靠地联系起来的字符、编码等数据；

（五）电子签名验证数据，是指用于验证电子签名的数据，包括代码、口令、算法或者公钥等。

本模块核验第34条五项用语含义：五项用语含义均符合本条定义的，第34条要求成立。
上述概念的具体认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms

open CnLaw CnLaw.Organization

@[legal_model] structure TermsFacts where
  /-- 第(一)项：电子签名人。 -/
  electronicSignatoryMeansHolderOfCreationDataActingInOwnOrRepresentedName : FactStatus
  /-- 第(二)项：电子签名依赖方。 -/
  relyingPartyMeansPersonActingInRelianceOnCertificateOrSignature : FactStatus
  /-- 第(三)项：电子签名认证证书。 -/
  certificateMeansDataMessageOrRecordVerifyingLinkBetweenSignatoryAndCreationData : FactStatus
  /-- 第(四)项：电子签名制作数据。 -/
  creationDataMeansCharactersCodesLinkingSignatureAndSignatory : FactStatus
  /-- 第(五)项：电子签名验证数据。 -/
  verificationDataMeansDataIncludingCodesPasswordsAlgorithmsOrPublicKeys : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34Terms :
    LegalModel (TermsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 34 "1"
       "本法中下列用语的含义：\n（一）电子签名人，是指持有电子签名制作数据并以本人身份或者以其所代表的人的名义实施电子签名的人；\n（二）电子签名依赖方，是指基于对电子签名认证证书或者电子签名的信赖从事有关活动的人；\n（三）电子签名认证证书，是指可证实电子签名人与电子签名制作数据有联系的数据电文或者其他电子记录；\n（四）电子签名制作数据，是指在电子签名过程中使用的，将电子签名与电子签名人可靠地联系起来的字符、编码等数据；\n（五）电子签名验证数据，是指用于验证电子签名的数据，包括代码、口令、算法或者公钥等。"
     methods := [.literal]
     conclusion := "第34条五项用语含义均符合本条定义的，第34条要求成立；任一项不符合的不成立。"
     scopeNote := "只核第34条五项用语含义：电子签名人、依赖方、认证证书、制作数据及验证数据的认定由外部事实或有权解释核定。"
     externalFacts := ["电子签名人定义是否符合", "电子签名依赖方定义是否符合", "电子签名认证证书定义是否符合", "电子签名制作数据定义是否符合", "电子签名验证数据定义是否符合"] },
   fun f =>
     ((f.electronicSignatoryMeansHolderOfCreationDataActingInOwnOrRepresentedName.and
        f.relyingPartyMeansPersonActingInRelianceOnCertificateOrSignature).and
        (f.certificateMeansDataMessageOrRecordVerifyingLinkBetweenSignatoryAndCreationData.and
          (f.creationDataMeansCharactersCodesLinkingSignatureAndSignatory.and
            f.verificationDataMeansDataIncludingCodesPasswordsAlgorithmsOrPublicKeys)))⟩

theorem art34_terms_iff (f : TermsFacts) :
    art34Terms.expected f = .established ↔
      (f.electronicSignatoryMeansHolderOfCreationDataActingInOwnOrRepresentedName = .established ∧
        f.relyingPartyMeansPersonActingInRelianceOnCertificateOrSignature = .established ∧
        f.certificateMeansDataMessageOrRecordVerifyingLinkBetweenSignatoryAndCreationData = .established ∧
        f.creationDataMeansCharactersCodesLinkingSignatureAndSignatory = .established ∧
        f.verificationDataMeansDataIncludingCodesPasswordsAlgorithmsOrPublicKeys = .established) := by
  unfold art34Terms
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art34_terms_negated_iff (f : TermsFacts) :
    art34Terms.expected f = .negated ↔
      (f.electronicSignatoryMeansHolderOfCreationDataActingInOwnOrRepresentedName = .negated ∨
        f.relyingPartyMeansPersonActingInRelianceOnCertificateOrSignature = .negated ∨
        f.certificateMeansDataMessageOrRecordVerifyingLinkBetweenSignatoryAndCreationData = .negated ∨
        f.creationDataMeansCharactersCodesLinkingSignatureAndSignatory = .negated ∨
        f.verificationDataMeansDataIncludingCodesPasswordsAlgorithmsOrPublicKeys = .negated) := by
  unfold art34Terms
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art34_terms_edges :
    art34Terms.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art34Terms.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art34Terms.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art34Terms.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art34Terms.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art34Terms.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art34Terms.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34Terms.reading.source.provision.article.base,
        art34Terms.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms
