import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第五十一条：开放许可的实施、年费减免与许可类型限制

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第五十一条分三款：

第一款：任何单位或者个人有意愿实施开放许可的专利的，以书面方式通知专利权人，并依照公告的许可使用费支付方式、标准支付许可使用费后，即获得专利实施许可。

第二款：开放许可实施期间，对专利权人缴纳专利年费相应给予减免。

第三款：实行开放许可的专利权人可以与被许可人就许可使用费进行协商后给予普通许可，但不得就该专利给予独占或者排他许可。

本模块按三款分别建模：第1款通知、缴费与获得许可条件规范；第2款年费减免条件规范；第3款普通许可协商与禁止独占、排他许可三项合取。
本模块不认定立法缺陷；意向、书面通知、许可费支付及年费减免的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 任何单位或者个人有意愿实施开放许可的专利。 -/
  anyUnitOrIndividualWillingToImplementOpenLicensedPatent : FactStatus
  /-- 以书面方式通知专利权人。 -/
  notifiesPatenteeInWriting : FactStatus
  /-- 依照公告的许可使用费支付方式、标准支付许可使用费。 -/
  paysLicensingFeeAccordingToAnnouncedMethodAndStandard : FactStatus
  /-- 获得专利实施许可。 -/
  obtainsPatentImplementationLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "1"
       "任何单位或者个人有意愿实施开放许可的专利的，以书面方式通知专利权人，并依照公告的许可使用费支付方式、标准支付许可使用费后，即获得专利实施许可。"
     methods := [.literal]
     conclusion := "有意愿实施开放许可专利的，须书面通知 ∧ 按公告方式标准支付许可费后获得实施许可；无意愿视为未触发。"
     scopeNote := "只核第51条第1款使用者获得开放许可条件：意愿、书面通知、许可费支付方式标准和实施许可获得的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有意愿实施开放许可的专利", "是否以书面方式通知专利权人", "是否依照公告的许可使用费支付方式、标准支付许可使用费", "是否获得专利实施许可"] },
   fun f =>
     f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent.not.or
       (f.notifiesPatenteeInWriting.and
         (f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard.and
           f.obtainsPatentImplementationLicense))⟩

theorem art51_paragraph1_iff (f : Paragraph1Facts) :
    art51Paragraph1.expected f = .established ↔
      (f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent = .negated ∨
        (f.notifiesPatenteeInWriting = .established ∧
          f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard = .established ∧
          f.obtainsPatentImplementationLicense = .established)) := by
  unfold art51Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art51_paragraph1_negated_iff (f : Paragraph1Facts) :
    art51Paragraph1.expected f = .negated ↔
      (f.anyUnitOrIndividualWillingToImplementOpenLicensedPatent = .established ∧
        (f.notifiesPatenteeInWriting = .negated ∨
          f.paysLicensingFeeAccordingToAnnouncedMethodAndStandard = .negated ∨
          f.obtainsPatentImplementationLicense = .negated)) := by
  unfold art51Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art51_paragraph1_edges :
    art51Paragraph1.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art51Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art51Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art51Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art51Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art51Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art51Paragraph1.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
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

@[legal_model] structure Paragraph3Facts where
  /-- 与被许可人就许可使用费协商后给予普通许可。 -/
  mayNegotiateFeeAndGrantOrdinaryLicense : FactStatus
  /-- 不得就该专利给予独占许可。 -/
  mayNotGrantExclusiveLicense : FactStatus
  /-- 不得就该专利给予排他许可。 -/
  mayNotGrantSoleLicense : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 51 "3"
       "实行开放许可的专利权人可以与被许可人就许可使用费进行协商后给予普通许可，但不得就该专利给予独占或者排他许可。"
     methods := [.literal]
     conclusion := "第51条第3款可协商给予普通许可 ∧ 不得给予独占许可 ∧ 不得给予排他许可 三项全部成立 → 第3款要求成立。"
     scopeNote := "只核第51条第3款开放许可的许可类型限制：普通许可、独占许可、排他许可及许可费协商认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否可以与被许可人就许可使用费协商后给予普通许可", "是否不得给予独占许可", "是否不得给予排他许可"] },
   fun f =>
     (f.mayNegotiateFeeAndGrantOrdinaryLicense.and
        f.mayNotGrantExclusiveLicense).and
        f.mayNotGrantSoleLicense⟩

theorem art51_paragraph3_iff (f : Paragraph3Facts) :
    art51Paragraph3.expected f = .established ↔
      (f.mayNegotiateFeeAndGrantOrdinaryLicense = .established ∧
        f.mayNotGrantExclusiveLicense = .established ∧
        f.mayNotGrantSoleLicense = .established) := by
  unfold art51Paragraph3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art51_paragraph3_negated_iff (f : Paragraph3Facts) :
    art51Paragraph3.expected f = .negated ↔
      (f.mayNegotiateFeeAndGrantOrdinaryLicense = .negated ∨
        f.mayNotGrantExclusiveLicense = .negated ∨
        f.mayNotGrantSoleLicense = .negated) := by
  unfold art51Paragraph3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art51_paragraph3_edges :
    art51Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art51Paragraph3.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art51Paragraph3.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art51Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art51Paragraph3.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art51Paragraph1.reading.source.provision.article.base,
        art51Paragraph1.reading.source.provision.paragraph),
     (art51Paragraph2.reading.source.provision.article.base,
        art51Paragraph2.reading.source.provision.paragraph),
     (art51Paragraph3.reading.source.provision.article.base,
        art51Paragraph3.reading.source.provision.paragraph)] =
      [(51, "1"), (51, "2"), (51, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation
