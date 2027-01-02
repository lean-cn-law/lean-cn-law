import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二条：领事官员国籍与任命同意

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二条：

领事官员应当是具有派遣国国籍的人。如果委派具有中国或者第三国国籍的人或者派遣国在中国永久居留的人为领事官员，必须征得中国主管机关的同意。中国主管机关可以随时撤销此项同意。

本模块分句核验第2条：
- 第一句：领事官员具有派遣国国籍 → 国籍要求成立。
- 第二句：委派具有中国或第三国国籍的人或派遣国在中国永久居留的人为领事官员 → 须征得中国主管机关同意（条件式：不属该情形或已征得同意时要求成立）。
- 第三句：中国主管机关可以随时撤销此项同意 → 撤销权要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 2, "1"⟩
  quotation := "领事官员应当是具有派遣国国籍的人。如果委派具有中国或者第三国国籍的人或者派遣国在中国永久居留的人为领事官员，必须征得中国主管机关的同意。中国主管机关可以随时撤销此项同意。"

@[legal_model] structure NationalityFacts where
  /-- 领事官员是具有派遣国国籍的人。 -/
  consularOfficerIsOfSendingStateNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2NationalityRequirement :
    LegalModel (NationalityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "领事官员具有派遣国国籍的，第2条第一句要求成立；否则不成立。"
     scopeNote := "只核第2条第一句：领事官员身份及派遣国国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员是否具有派遣国国籍。"] },
   fun f => f.consularOfficerIsOfSendingStateNationality⟩

theorem art2_nationality_iff (f : NationalityFacts) :
    art2NationalityRequirement.expected f = .established ↔
      f.consularOfficerIsOfSendingStateNationality = .established := by
  unfold art2NationalityRequirement
  rfl

theorem art2_nationality_negated_iff (f : NationalityFacts) :
    art2NationalityRequirement.expected f = .negated ↔
      f.consularOfficerIsOfSendingStateNationality = .negated := by
  unfold art2NationalityRequirement
  rfl

theorem art2_nationality_edges :
    art2NationalityRequirement.expected ⟨.established⟩ = .established ∧
    art2NationalityRequirement.expected ⟨.negated⟩ = .negated ∧
    art2NationalityRequirement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ConsentFacts where
  /-- 委派具有中国或者第三国国籍的人或者派遣国在中国永久居留的人为领事官员。 -/
  appointeeHasChineseOrThirdStateNationalityOrPermanentResidence : FactStatus
  /-- 征得中国主管机关的同意。 -/
  consentObtainedFromChineseCompetentAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ConsentRequirement :
    LegalModel (ConsentFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "不属于委派具有中国或第三国国籍或派遣国在华永久居留人员情形 ∨ 已征得中国主管机关同意的，第2条第二句要求成立；属该情形而未征得同意的不成立。"
     scopeNote := "只核第2条第二句条件式：被委派人国籍或永居身份及中国主管机关同意的认定由外部事实或有权解释核定。"
     externalFacts := ["是否委派具有中国或者第三国国籍的人或者派遣国在中国永久居留的人为领事官员，是否征得中国主管机关的同意。"] },
   fun f =>
     f.appointeeHasChineseOrThirdStateNationalityOrPermanentResidence.not.or
       f.consentObtainedFromChineseCompetentAuthority⟩

theorem art2_consent_iff (f : ConsentFacts) :
    art2ConsentRequirement.expected f = .established ↔
      (f.appointeeHasChineseOrThirdStateNationalityOrPermanentResidence = .negated ∨
        f.consentObtainedFromChineseCompetentAuthority = .established) := by
  unfold art2ConsentRequirement
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art2_consent_negated_iff (f : ConsentFacts) :
    art2ConsentRequirement.expected f = .negated ↔
      (f.appointeeHasChineseOrThirdStateNationalityOrPermanentResidence = .established ∧
        f.consentObtainedFromChineseCompetentAuthority = .negated) := by
  unfold art2ConsentRequirement
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art2_consent_edges :
    art2ConsentRequirement.expected ⟨.negated, .negated⟩ = .established ∧
    art2ConsentRequirement.expected ⟨.established, .established⟩ = .established ∧
    art2ConsentRequirement.expected ⟨.established, .negated⟩ = .negated ∧
    art2ConsentRequirement.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure RevocationFacts where
  /-- 中国主管机关可以随时撤销此项同意。 -/
  chineseCompetentAuthorityMayRevokeConsentAtAnyTime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2Revocation :
    LegalModel (RevocationFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "中国主管机关可以随时撤销此项同意的，第2条第三句要求成立；否则不成立。"
     scopeNote := "只核第2条第三句：撤销权及随时撤销的认定由外部事实或有权解释核定；“可以”为裁量性规范。"
     externalFacts := ["中国主管机关是否可以随时撤销此项同意。"] },
   fun f => f.chineseCompetentAuthorityMayRevokeConsentAtAnyTime⟩

theorem art2_revocation_iff (f : RevocationFacts) :
    art2Revocation.expected f = .established ↔
      f.chineseCompetentAuthorityMayRevokeConsentAtAnyTime = .established := by
  unfold art2Revocation
  rfl

theorem art2_revocation_negated_iff (f : RevocationFacts) :
    art2Revocation.expected f = .negated ↔
      f.chineseCompetentAuthorityMayRevokeConsentAtAnyTime = .negated := by
  unfold art2Revocation
  rfl

theorem art2_revocation_edges :
    art2Revocation.expected ⟨.established⟩ = .established ∧
    art2Revocation.expected ⟨.negated⟩ = .negated ∧
    art2Revocation.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2NationalityRequirement.reading.source.provision.article.base,
        art2NationalityRequirement.reading.source.provision.paragraph),
     (art2ConsentRequirement.reading.source.provision.article.base,
        art2ConsentRequirement.reading.source.provision.paragraph),
     (art2Revocation.reading.source.provision.article.base,
        art2Revocation.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "1"), (2, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent
