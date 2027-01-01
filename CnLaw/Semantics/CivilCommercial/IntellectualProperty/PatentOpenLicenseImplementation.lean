import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第五十一条：开放许可的实施、年费减免与许可类型限制

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第五十一条分三款：

第一款：任何单位或者个人有意愿实施开放许可的专利的，以书面方式通知专利权人，并依照公告的许可使用费支付方式、标准支付许可使用费后，即获得专利实施许可。

第二款：开放许可实施期间，对专利权人缴纳专利年费相应给予减免。

第三款：实行开放许可的专利权人可以与被许可人就许可使用费进行协商后给予普通许可，但不得就该专利给予独占或者排他许可。

第一款推导单位或个人是否依本款取得实施许可。只有意愿并不负有必须完成通知和付款的义务。
第二款核对条件式的履行。第三款分别推导协商后给予普通许可的授权和具体授予行为是否落入禁止范围。
意愿、通知、付款、开放许可的实施情况和具体许可类型由外部证据核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 该单位或个人有意愿实施本项开放许可的专利。 -/
  anyUnitOrIndividualWillingToImplementOpenLicensedPatent : FactStatus
  /-- 该单位或个人已以书面方式通知专利权人。 -/
  notifiesPatenteeInWriting : FactStatus
  /-- 已按公告的支付方式和标准支付许可使用费。 -/
  paysLicensingFeeAccordingToAnnouncedMethodAndStandard : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "1"
       "任何单位或者个人有意愿实施开放许可的专利的，以书面方式通知专利权人，并依照公告的许可使用费支付方式、标准支付许可使用费后，即获得专利实施许可。"
     methods := [.literal]
     conclusion := "对同一主体和同一开放许可专利，实施意愿、书面通知和按公告方式及标准付款三项齐备，即依本款取得实施许可。"
     scopeNote := "只判断通过第一款取得许可的效果。要件不齐不表示违法，不判断其他许可路径，也不另要求权利人确认。"
     externalFacts := ["实施开放许可专利的意愿", "书面通知专利权人的事实", "依公告方式和标准支付使用费的事实"] },
   fun f => f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent.and (f.notifiesPatenteeInWriting.and f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard)⟩

theorem art51_paragraph1_iff (f : Paragraph1Facts) :
    art51Paragraph1.expected f = .established ↔
      f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent = .established ∧
      (f.notifiesPatenteeInWriting = .established ∧ f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard = .established) := by
  unfold art51Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art51_paragraph1_negated_iff (f : Paragraph1Facts) :
    art51Paragraph1.expected f = .negated ↔
      f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent = .negated ∨
      (f.notifiesPatenteeInWriting = .negated ∨ f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard = .negated) := by
  unfold art51Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art51_paragraph1_edges :
    art51Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art51Paragraph1.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art51Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art51Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art51Paragraph1.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art51Paragraph1.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art51Paragraph1.expected ⟨.established, .undetermined, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.undetermined, .undetermined, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

/-- 只有意愿时未触发。书面通知和付款也齐备时，无须另输入获许可或确认的结论。 -/
theorem art51_paragraph1_acquisition :
    art51Paragraph1.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.established, .established, .established⟩ = .established := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 开放许可实施期间。 -/
  duringOpenLicenseImplementationPeriod : FactStatus
  /-- 对专利权人缴纳专利年费相应给予减免。 -/
  annualFeeReductionGrantedAccordingly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "2"
       "开放许可实施期间，对专利权人缴纳专利年费相应给予减免。"
     methods := [.literal]
     conclusion := "开放许可实施期间，对专利权人缴纳年费相应给予减免；非实施期间视为未触发。"
     scopeNote := "只核第51条第2款年费减免：开放许可实施期间起止、减免幅度及认定由外部事实或有权解释核定。"
     externalFacts := ["是否处于开放许可实施期间", "是否对专利权人缴纳专利年费相应给予减免"] },
   fun f =>
     f.duringOpenLicenseImplementationPeriod.not.or
       f.annualFeeReductionGrantedAccordingly⟩

theorem art51_paragraph2_iff (f : Paragraph2Facts) :
    art51Paragraph2.expected f = .established ↔
      (f.duringOpenLicenseImplementationPeriod = .negated ∨
        f.annualFeeReductionGrantedAccordingly = .established) := by
  unfold art51Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art51_paragraph2_negated_iff (f : Paragraph2Facts) :
    art51Paragraph2.expected f = .negated ↔
      (f.duringOpenLicenseImplementationPeriod = .established ∧
        f.annualFeeReductionGrantedAccordingly = .negated) := by
  unfold art51Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art51_paragraph2_edges :
    art51Paragraph2.expected ⟨.negated, .negated⟩ = .established ∧
    art51Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art51Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art51Paragraph2.expected ⟨.undetermined, .established⟩ = .established ∧
    art51Paragraph2.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art51Paragraph2.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure OrdinaryLicenseFacts where
  /-- 专利权人对该专利实行开放许可。 -/
  patenteeImplementsOpenLicense : FactStatus
  /-- 已与被许可人就许可使用费进行协商。 -/
  negotiatedFeeWithLicensee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph3Ordinary :
    LegalModel (OrdinaryLicenseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "3"
       "实行开放许可的专利权人可以与被许可人就许可使用费进行协商后给予普通许可，但不得就该专利给予独占或者排他许可。"
     methods := [.literal]
     conclusion := "实行开放许可的专利权人与被许可人就使用费协商后，可以给予普通许可。"
     scopeNote := "只问本款所列协商途径是否适用。不要求实际授予，也不把未协商解释为一切途径下的禁止。"
     externalFacts := ["该专利实行开放许可的事实", "与被许可人就使用费协商的事实"] },
   fun f => f.patenteeImplementsOpenLicense.and f.negotiatedFeeWithLicensee⟩

theorem art51_paragraph3_ordinary_iff (f : OrdinaryLicenseFacts) :
    art51Paragraph3Ordinary.expected f = .established ↔
      f.patenteeImplementsOpenLicense = .established ∧
      f.negotiatedFeeWithLicensee = .established := by
  unfold art51Paragraph3Ordinary
  simp only [FactStatus.and_eq_established_iff]

theorem art51_paragraph3_ordinary_negated_iff (f : OrdinaryLicenseFacts) :
    art51Paragraph3Ordinary.expected f = .negated ↔
      f.patenteeImplementsOpenLicense = .negated ∨
      f.negotiatedFeeWithLicensee = .negated := by
  unfold art51Paragraph3Ordinary
  simp only [FactStatus.and_eq_negated_iff]

theorem art51_paragraph3_ordinary_edges :
    art51Paragraph3Ordinary.expected ⟨.established, .established⟩ = .established ∧
    art51Paragraph3Ordinary.expected ⟨.established, .negated⟩ = .negated ∧
    art51Paragraph3Ordinary.expected ⟨.negated, .established⟩ = .negated ∧
    art51Paragraph3Ordinary.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art51Paragraph3Ordinary.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art51Paragraph3Ordinary.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art51Paragraph3Ordinary.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure Paragraph3Facts where
  /-- 授予行为发生时，专利权人对该专利实行开放许可。 -/
  patenteeImplementsOpenLicense : FactStatus
  /-- 就该专利给予独占许可。 -/
  grantsExclusiveLicense : FactStatus
  /-- 就该专利给予排他许可。 -/
  grantsSoleLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "3"
       "实行开放许可的专利权人可以与被许可人就许可使用费进行协商后给予普通许可，但不得就该专利给予独占或者排他许可。"
     methods := [.literal]
     conclusion := "专利权人实行开放许可时，就同一专利给予独占或者排他许可，落入本款禁止范围。"
     scopeNote := "成立表示落入禁止范围。许可费协商不解除该禁止。不评价合同效力及其他法律后果。"
     externalFacts := ["授予时该专利的开放许可状态", "给予独占许可的事实", "给予排他许可的事实"] },
   fun f => f.patenteeImplementsOpenLicense.and (f.grantsExclusiveLicense.or f.grantsSoleLicense)⟩

theorem art51_paragraph3_iff (f : Paragraph3Facts) :
    art51Paragraph3.expected f = .established ↔
      f.patenteeImplementsOpenLicense = .established ∧
      (f.grantsExclusiveLicense = .established ∨ f.grantsSoleLicense = .established) := by
  unfold art51Paragraph3
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art51_paragraph3_negated_iff (f : Paragraph3Facts) :
    art51Paragraph3.expected f = .negated ↔
      f.patenteeImplementsOpenLicense = .negated ∨
      (f.grantsExclusiveLicense = .negated ∧ f.grantsSoleLicense = .negated) := by
  unfold art51Paragraph3
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art51_paragraph3_edges :
    art51Paragraph3.expected ⟨.established, .established, .negated⟩ = .established ∧
    art51Paragraph3.expected ⟨.established, .negated, .established⟩ = .established ∧
    art51Paragraph3.expected ⟨.established, .established, .undetermined⟩ = .established ∧
    art51Paragraph3.expected ⟨.established, .undetermined, .established⟩ = .established ∧
    art51Paragraph3.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art51Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art51Paragraph3.expected ⟨.negated, .undetermined, .established⟩ = .negated ∧
    art51Paragraph3.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art51Paragraph3.expected ⟨.undetermined, .negated, .negated⟩ = .negated ∧
    art51Paragraph3.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art51Paragraph3.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art51Paragraph3.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

example :
    [art51Paragraph1.reading.source,
     art51Paragraph2.reading.source,
     art51Paragraph3Ordinary.reading.source,
     art51Paragraph3.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(51, "1"), (51, "2"), (51, "3"), (51, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation
