import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二条：使馆外交人员国籍原则与同意、撤销

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二条：

使馆外交人员原则上应当是具有派遣国国籍的人。如果委派中国或者第三国国籍的人为使馆外交人员，必须征得中国主管机关的同意。中国主管机关可以随时撤销此项同意。

本模块分句核验第2条：
- 第一句：使馆外交人员原则上具有派遣国国籍 → 国籍原则要求成立。
- 第二句：委派中国或者第三国国籍的人为使馆外交人员 ∧ 征得中国主管机关同意 → 同意要求成立。
- 第三句：中国主管机关可以随时撤销此项同意 → 撤销权要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 2, "1"⟩
  quotation := "使馆外交人员原则上应当是具有派遣国国籍的人。如果委派中国或者第三国国籍的人为使馆外交人员，必须征得中国主管机关的同意。中国主管机关可以随时撤销此项同意。"

@[legal_model] structure NationalityPrincipleFacts where
  /-- 使馆外交人员原则上具有派遣国国籍。 -/
  diplomaticPersonnelHaveSendingStateNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2NationalityPrinciple :
    LegalModel (NationalityPrincipleFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "使馆外交人员原则上具有派遣国国籍的，第2条第一句国籍原则要求成立；否则不成立。"
     scopeNote := "只核第2条第一句：派遣国国籍原则的认定由外部事实或有权解释核定。"
     externalFacts := ["使馆外交人员是否原则上具有派遣国国籍。"] },
   fun f => f.diplomaticPersonnelHaveSendingStateNationality⟩

theorem art2_nationality_principle_iff (f : NationalityPrincipleFacts) :
    art2NationalityPrinciple.expected f = .established ↔
      f.diplomaticPersonnelHaveSendingStateNationality = .established := by
  unfold art2NationalityPrinciple
  rfl

theorem art2_nationality_principle_negated_iff (f : NationalityPrincipleFacts) :
    art2NationalityPrinciple.expected f = .negated ↔
      f.diplomaticPersonnelHaveSendingStateNationality = .negated := by
  unfold art2NationalityPrinciple
  rfl

theorem art2_nationality_principle_edges :
    art2NationalityPrinciple.expected ⟨.established⟩ = .established ∧
    art2NationalityPrinciple.expected ⟨.negated⟩ = .negated ∧
    art2NationalityPrinciple.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure ThirdStateNationalConsentFacts where
  /-- 委派中国或者第三国国籍的人为使馆外交人员。 -/
  appointsChineseOrThirdStateNational : FactStatus
  /-- 征得中国主管机关的同意。 -/
  obtainsConsentOfPRCCompetentAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ThirdStateNationalConsent :
    LegalModel (ThirdStateNationalConsentFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "委派中国或者第三国国籍的人为使馆外交人员 ∧ 征得中国主管机关同意的，第2条第二句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第2条第二句两要件：委派对象国籍与征得中国主管机关同意的认定由外部事实或有权解释核定。"
     externalFacts := ["是否委派中国或者第三国国籍的人为使馆外交人员，是否征得中国主管机关的同意。"] },
   fun f =>
     f.appointsChineseOrThirdStateNational.and
       f.obtainsConsentOfPRCCompetentAuthority⟩

theorem art2_third_state_national_consent_iff (f : ThirdStateNationalConsentFacts) :
    art2ThirdStateNationalConsent.expected f = .established ↔
      (f.appointsChineseOrThirdStateNational = .established ∧
        f.obtainsConsentOfPRCCompetentAuthority = .established) := by
  unfold art2ThirdStateNationalConsent
  simp only [FactStatus.and_eq_established_iff]

theorem art2_third_state_national_consent_negated_iff (f : ThirdStateNationalConsentFacts) :
    art2ThirdStateNationalConsent.expected f = .negated ↔
      (f.appointsChineseOrThirdStateNational = .negated ∨
        f.obtainsConsentOfPRCCompetentAuthority = .negated) := by
  unfold art2ThirdStateNationalConsent
  simp only [FactStatus.and_eq_negated_iff]

theorem art2_third_state_national_consent_edges :
    art2ThirdStateNationalConsent.expected ⟨.established, .established⟩ = .established ∧
    art2ThirdStateNationalConsent.expected ⟨.negated, .established⟩ = .negated ∧
    art2ThirdStateNationalConsent.expected ⟨.established, .negated⟩ = .negated ∧
    art2ThirdStateNationalConsent.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RevocationOfConsentFacts where
  /-- 中国主管机关可以随时撤销此项同意。 -/
  consentMayBeRevokedByChinaCompetentAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2RevocationOfConsent :
    LegalModel (RevocationOfConsentFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "中国主管机关可以随时撤销此项同意的，第2条第三句要求成立；否则不成立。"
     scopeNote := "只核第2条第三句：撤销权及随时撤销的认定由外部事实或有权解释核定；“可以撤销”为裁量性规范，由输入事实标明是否撤销。"
     externalFacts := ["中国主管机关是否可以随时撤销此项同意。"] },
   fun f => f.consentMayBeRevokedByChinaCompetentAuthority⟩

theorem art2_revocation_of_consent_iff (f : RevocationOfConsentFacts) :
    art2RevocationOfConsent.expected f = .established ↔
      f.consentMayBeRevokedByChinaCompetentAuthority = .established := by
  unfold art2RevocationOfConsent
  rfl

theorem art2_revocation_of_consent_negated_iff (f : RevocationOfConsentFacts) :
    art2RevocationOfConsent.expected f = .negated ↔
      f.consentMayBeRevokedByChinaCompetentAuthority = .negated := by
  unfold art2RevocationOfConsent
  rfl

theorem art2_revocation_of_consent_edges :
    art2RevocationOfConsent.expected ⟨.established⟩ = .established ∧
    art2RevocationOfConsent.expected ⟨.negated⟩ = .negated ∧
    art2RevocationOfConsent.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2NationalityPrinciple.reading.source.provision.article.base,
        art2NationalityPrinciple.reading.source.provision.paragraph),
     (art2ThirdStateNationalConsent.reading.source.provision.article.base,
        art2ThirdStateNationalConsent.reading.source.provision.paragraph),
     (art2RevocationOfConsent.reading.source.provision.article.base,
        art2RevocationOfConsent.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "1"), (2, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality
