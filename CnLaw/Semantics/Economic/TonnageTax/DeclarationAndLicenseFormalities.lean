import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第七条：申报纳税、执照交验与不可抗力停泊

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第七条：

应税船舶在进入港口办理入境手续时，应当向海关申报纳税领取吨税执照，或者交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶在离开港口办理出境手续时，应当交验吨税执照（或者申请核验吨税执照电子信息）。

应税船舶负责人申领吨税执照时，应当向海关提供下列文件：
（一）船舶国籍证书或者海事部门签发的船舶国籍证书收存证明；
（二）船舶吨位证明。

应税船舶因不可抗力在未设立海关地点停泊的，船舶负责人应当立即向附近海关报告，并在不可抗力原因消除后，依照本法规定向海关申报纳税。

本模块分三款核验第7条：
- 第1款：入境手续时申报纳税领取执照或交验执照/核验电子信息 ∧ 出境手续时交验执照或核验电子信息。
- 第2款：申领执照提供国籍证书或收存证明 ∧ 船舶吨位证明。
- 第3款：不可抗力在未设海关地点停泊 ∧ 立即报告附近海关 ∧ 不可抗力消除后依法申报纳税。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_051", "2017-12-27", 7, "1"⟩
  quotation := "应税船舶在进入港口办理入境手续时，应当向海关申报纳税领取吨税执照，或者交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶在离开港口办理出境手续时，应当交验吨税执照（或者申请核验吨税执照电子信息）。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_051", "2017-12-27", 7, "2"⟩
  quotation := "应税船舶负责人申领吨税执照时，应当向海关提供下列文件：\n（一）船舶国籍证书或者海事部门签发的船舶国籍证书收存证明；\n（二）船舶吨位证明。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_051", "2017-12-27", 7, "3"⟩
  quotation := "应税船舶因不可抗力在未设立海关地点停泊的，船舶负责人应当立即向附近海关报告，并在不可抗力原因消除后，依照本法规定向海关申报纳税。"

@[legal_model] structure EntryExitFormalitiesFacts where
  /-- 入境办理入境手续时向海关申报纳税领取吨税执照，或者交验执照或核验电子信息。 -/
  entryDeclaresPaysAndObtainsOrVerifiesLicense : FactStatus
  /-- 出境办理出境手续时交验吨税执照或者核验电子信息。 -/
  exitPresentsLicenseOrVerifiesElectronicInfo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7EntryExitFormalities :
    LegalModel (EntryExitFormalitiesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "入境手续申报纳税并领证或交验核验 ∧ 出境手续交验执照或核验电子信息的，第7条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第1款两要件：入境与出境手续中申报、领证与交验核验方式的认定由外部事实或有权解释核定。"
     externalFacts := ["是否入境手续时申报纳税领取吨税执照或交验执照或核验电子信息，是否出境手续时交验执照或核验电子信息。"] },
   fun f =>
     f.entryDeclaresPaysAndObtainsOrVerifiesLicense.and
       f.exitPresentsLicenseOrVerifiesElectronicInfo⟩

theorem art7_entry_exit_formalities_iff (f : EntryExitFormalitiesFacts) :
    art7EntryExitFormalities.expected f = .established ↔
      (f.entryDeclaresPaysAndObtainsOrVerifiesLicense = .established ∧
        f.exitPresentsLicenseOrVerifiesElectronicInfo = .established) := by
  unfold art7EntryExitFormalities
  simp only [FactStatus.and_eq_established_iff]

theorem art7_entry_exit_formalities_negated_iff (f : EntryExitFormalitiesFacts) :
    art7EntryExitFormalities.expected f = .negated ↔
      (f.entryDeclaresPaysAndObtainsOrVerifiesLicense = .negated ∨
        f.exitPresentsLicenseOrVerifiesElectronicInfo = .negated) := by
  unfold art7EntryExitFormalities
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_entry_exit_formalities_edges :
    art7EntryExitFormalities.expected ⟨.established, .established⟩ = .established ∧
    art7EntryExitFormalities.expected ⟨.negated, .established⟩ = .negated ∧
    art7EntryExitFormalities.expected ⟨.established, .negated⟩ = .negated ∧
    art7EntryExitFormalities.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure LicenseApplicationDocumentsFacts where
  /-- 提供船舶国籍证书或者海事部门签发的船舶国籍证书收存证明。 -/
  nationalityCertificateOrDepositCertificate : FactStatus
  /-- 提供船舶吨位证明。 -/
  shipTonnageCertificate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7LicenseApplicationDocuments :
    LegalModel (LicenseApplicationDocumentsFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "申领执照提供国籍证书或收存证明 ∧ 船舶吨位证明的，第7条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条第2款两要件：申领文件类型与出具主体的认定由外部事实或有权解释核定。"
     externalFacts := ["是否提供船舶国籍证书或者海事部门签发的船舶国籍证书收存证明，是否提供船舶吨位证明。"] },
   fun f =>
     f.nationalityCertificateOrDepositCertificate.and
       f.shipTonnageCertificate⟩

theorem art7_license_application_documents_iff (f : LicenseApplicationDocumentsFacts) :
    art7LicenseApplicationDocuments.expected f = .established ↔
      (f.nationalityCertificateOrDepositCertificate = .established ∧
        f.shipTonnageCertificate = .established) := by
  unfold art7LicenseApplicationDocuments
  simp only [FactStatus.and_eq_established_iff]

theorem art7_license_application_documents_negated_iff (f : LicenseApplicationDocumentsFacts) :
    art7LicenseApplicationDocuments.expected f = .negated ↔
      (f.nationalityCertificateOrDepositCertificate = .negated ∨
        f.shipTonnageCertificate = .negated) := by
  unfold art7LicenseApplicationDocuments
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_license_application_documents_edges :
    art7LicenseApplicationDocuments.expected ⟨.established, .established⟩ = .established ∧
    art7LicenseApplicationDocuments.expected ⟨.negated, .established⟩ = .negated ∧
    art7LicenseApplicationDocuments.expected ⟨.established, .negated⟩ = .negated ∧
    art7LicenseApplicationDocuments.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ForceMajeureAnchorageFacts where
  /-- 应税船舶因不可抗力在未设立海关地点停泊。 -/
  berthsAtNonCustomsLocationDueToForceMajeure : FactStatus
  /-- 船舶负责人应当立即向附近海关报告。 -/
  immediatelyReportsToNearbyCustoms : FactStatus
  /-- 不可抗力原因消除后依照本法规定向海关申报纳税。 -/
  declaresAndPaysAfterForceMajeureEliminated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7ForceMajeureAnchorage :
    LegalModel (ForceMajeureAnchorageFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "不可抗力在未设海关地点停泊 ∧ 立即报告附近海关 ∧ 不可抗力消除后依法申报纳税的，第7条第3款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第7条第3款三要件：不可抗力、立即报告与消除后申报纳税的认定由外部事实或有权解释核定。"
     externalFacts := ["是否因不可抗力在未设立海关地点停泊，是否立即向附近海关报告，是否在不可抗力原因消除后依照本法规定向海关申报纳税。"] },
   fun f =>
     (f.berthsAtNonCustomsLocationDueToForceMajeure.and
        f.immediatelyReportsToNearbyCustoms).and
        f.declaresAndPaysAfterForceMajeureEliminated⟩

theorem art7_force_majeure_anchorage_iff (f : ForceMajeureAnchorageFacts) :
    art7ForceMajeureAnchorage.expected f = .established ↔
      (f.berthsAtNonCustomsLocationDueToForceMajeure = .established ∧
        f.immediatelyReportsToNearbyCustoms = .established ∧
        f.declaresAndPaysAfterForceMajeureEliminated = .established) := by
  unfold art7ForceMajeureAnchorage
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_force_majeure_anchorage_negated_iff (f : ForceMajeureAnchorageFacts) :
    art7ForceMajeureAnchorage.expected f = .negated ↔
      (f.berthsAtNonCustomsLocationDueToForceMajeure = .negated ∨
        f.immediatelyReportsToNearbyCustoms = .negated ∨
        f.declaresAndPaysAfterForceMajeureEliminated = .negated) := by
  unfold art7ForceMajeureAnchorage
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_force_majeure_anchorage_edges :
    art7ForceMajeureAnchorage.expected ⟨.established, .established, .established⟩ = .established ∧
    art7ForceMajeureAnchorage.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art7ForceMajeureAnchorage.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7ForceMajeureAnchorage.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7ForceMajeureAnchorage.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7EntryExitFormalities.reading.source.provision.article.base,
        art7EntryExitFormalities.reading.source.provision.paragraph),
     (art7LicenseApplicationDocuments.reading.source.provision.article.base,
        art7LicenseApplicationDocuments.reading.source.provision.paragraph),
     (art7ForceMajeureAnchorage.reading.source.provision.article.base,
        art7ForceMajeureAnchorage.reading.source.provision.paragraph)] =
      [(7, "1"), (7, "2"), (7, "3")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities
