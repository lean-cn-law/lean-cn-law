import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第五十条：专利开放许可声明与撤回

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第五十条分两款：

第一款：专利权人自愿以书面方式向国务院专利行政部门声明愿意许可任何单位或者个人实施其专利，并明确许可使用费支付方式、标准的，由国务院专利行政部门予以公告，实行开放许可。就实用新型、外观设计专利提出开放许可声明的，应当提供专利权评价报告。

第二款：专利权人撤回开放许可声明的，应当以书面方式提出，并由国务院专利行政部门予以公告。开放许可声明被公告撤回的，不影响在先给予的开放许可的效力。

本模块按款及句分别建模：第1款前段开放许可声明条件规范；第1款后段实用新型、外观设计专利权评价报告条件规范；第2款撤回、公告及不影响在先许可条件规范。
本模块不认定立法缺陷；书面声明、许可费支付方式标准、公告及评价报告的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1LicenseFacts where
  /-- 专利权人自愿以书面方式声明愿意许可任何单位或者个人实施其专利。 -/
  patenteeDeclaresInWritingWillingnessToLicenseAnyUnitOrIndividual : FactStatus
  /-- 明确许可使用费支付方式、标准。 -/
  specifiesLicensingFeePaymentMethodAndStandard : FactStatus
  /-- 由国务院专利行政部门予以公告。 -/
  announcedByStateCouncilPatentAdministrationDepartment : FactStatus
  /-- 实行开放许可。 -/
  openLicenseImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50Paragraph1License :
    LegalModel (Paragraph1LicenseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 50 "1"
       "专利权人自愿以书面方式向国务院专利行政部门声明愿意许可任何单位或者个人实施其专利，并明确许可使用费支付方式、标准的，由国务院专利行政部门予以公告，实行开放许可。就实用新型、外观设计专利提出开放许可声明的，应当提供专利权评价报告。"
     methods := [.literal]
     conclusion := "专利权人书面声明并明确许可费支付方式标准的，专利行政部门应予公告并实行开放许可；未声明视为未触发。"
     scopeNote := "只核第50条第1款前段开放许可声明条件：自愿、书面、许可费支付方式和标准、公告及开放许可实行的认定由外部事实或有权解释核定；实用新型与外观设计评价报告另由独立模型核验。"
     externalFacts := ["专利权人是否自愿以书面方式声明愿意许可任何单位或者个人实施其专利", "是否明确许可使用费支付方式、标准", "是否由国务院专利行政部门予以公告", "是否实行开放许可"] },
   fun f =>
     (f.patenteeDeclaresInWritingWillingnessToLicenseAnyUnitOrIndividual.and
        f.specifiesLicensingFeePaymentMethodAndStandard).not.or
       (f.announcedByStateCouncilPatentAdministrationDepartment.and
         f.openLicenseImplemented)⟩

theorem art50_paragraph1_license_iff (f : Paragraph1LicenseFacts) :
    art50Paragraph1License.expected f = .established ↔
      ((f.patenteeDeclaresInWritingWillingnessToLicenseAnyUnitOrIndividual = .negated ∨
          f.specifiesLicensingFeePaymentMethodAndStandard = .negated) ∨
        (f.announcedByStateCouncilPatentAdministrationDepartment = .established ∧
          f.openLicenseImplemented = .established)) := by
  unfold art50Paragraph1License
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art50_paragraph1_license_negated_iff (f : Paragraph1LicenseFacts) :
    art50Paragraph1License.expected f = .negated ↔
      (f.patenteeDeclaresInWritingWillingnessToLicenseAnyUnitOrIndividual = .established ∧
        f.specifiesLicensingFeePaymentMethodAndStandard = .established ∧
        (f.announcedByStateCouncilPatentAdministrationDepartment = .negated ∨
          f.openLicenseImplemented = .negated)) := by
  unfold art50Paragraph1License
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  grind

theorem art50_paragraph1_license_edges :
    art50Paragraph1License.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art50Paragraph1License.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art50Paragraph1License.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art50Paragraph1License.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art50Paragraph1License.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art50Paragraph1License.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art50Paragraph1License.expected ⟨.undetermined, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph1EvaluationReportFacts where
  /-- 就实用新型、外观设计专利提出开放许可声明。 -/
  openLicenseDeclarationFiledForUtilityModelOrDesignPatent : FactStatus
  /-- 提供专利权评价报告。 -/
  providesPatentRightEvaluationReport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50Paragraph1EvaluationReport :
    LegalModel (Paragraph1EvaluationReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 50 "1"
       "专利权人自愿以书面方式向国务院专利行政部门声明愿意许可任何单位或者个人实施其专利，并明确许可使用费支付方式、标准的，由国务院专利行政部门予以公告，实行开放许可。就实用新型、外观设计专利提出开放许可声明的，应当提供专利权评价报告。"
     methods := [.literal]
     conclusion := "就实用新型、外观设计专利提出开放许可声明的，应当提供专利权评价报告；未提出视为未触发。"
     scopeNote := "只核第50条第1款后段实用新型、外观设计评价报告：专利类型、开放许可声明及专利权评价报告的认定由外部事实或有权解释核定。"
     externalFacts := ["是否就实用新型、外观设计专利提出开放许可声明", "是否提供专利权评价报告"] },
   fun f =>
     f.openLicenseDeclarationFiledForUtilityModelOrDesignPatent.not.or
       f.providesPatentRightEvaluationReport⟩

theorem art50_paragraph1_evaluation_report_iff (f : Paragraph1EvaluationReportFacts) :
    art50Paragraph1EvaluationReport.expected f = .established ↔
      (f.openLicenseDeclarationFiledForUtilityModelOrDesignPatent = .negated ∨
        f.providesPatentRightEvaluationReport = .established) := by
  unfold art50Paragraph1EvaluationReport
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art50_paragraph1_evaluation_report_negated_iff (f : Paragraph1EvaluationReportFacts) :
    art50Paragraph1EvaluationReport.expected f = .negated ↔
      (f.openLicenseDeclarationFiledForUtilityModelOrDesignPatent = .established ∧
        f.providesPatentRightEvaluationReport = .negated) := by
  unfold art50Paragraph1EvaluationReport
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art50_paragraph1_evaluation_report_edges :
    art50Paragraph1EvaluationReport.expected ⟨.negated, .negated⟩ = .established ∧
    art50Paragraph1EvaluationReport.expected ⟨.established, .established⟩ = .established ∧
    art50Paragraph1EvaluationReport.expected ⟨.established, .negated⟩ = .negated ∧
    art50Paragraph1EvaluationReport.expected ⟨.undetermined, .established⟩ = .established ∧
    art50Paragraph1EvaluationReport.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art50Paragraph1EvaluationReport.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 专利权人撤回开放许可声明。 -/
  patenteeWithdrawsOpenLicenseDeclaration : FactStatus
  /-- 以书面方式提出撤回。 -/
  withdrawalSubmittedInWriting : FactStatus
  /-- 由国务院专利行政部门予以公告。 -/
  withdrawalAnnouncedByStateCouncilPatentAdministrationDepartment : FactStatus
  /-- 开放许可声明被公告撤回不影响在先给予的开放许可效力。 -/
  priorOpenLicensesUnaffectedByAnnouncedWithdrawal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 50 "2"
       "专利权人撤回开放许可声明的，应当以书面方式提出，并由国务院专利行政部门予以公告。开放许可声明被公告撤回的，不影响在先给予的开放许可的效力。"
     methods := [.literal]
     conclusion := "专利权人撤回开放许可声明的，须以书面提出、由专利行政部门公告且不影响在先开放许可效力；未撤回视为未触发。"
     scopeNote := "只核第50条第2款撤回程序与效力：撤回声明、书面提出、公告及在先许可效力认定由外部事实或有权解释核定。"
     externalFacts := ["专利权人是否撤回开放许可声明", "是否以书面方式提出", "是否由国务院专利行政部门予以公告", "公告撤回是否不影响在先给予的开放许可的效力"] },
   fun f =>
     f.patenteeWithdrawsOpenLicenseDeclaration.not.or
       (f.withdrawalSubmittedInWriting.and
         (f.withdrawalAnnouncedByStateCouncilPatentAdministrationDepartment.and
           f.priorOpenLicensesUnaffectedByAnnouncedWithdrawal))⟩

theorem art50_paragraph2_iff (f : Paragraph2Facts) :
    art50Paragraph2.expected f = .established ↔
      (f.patenteeWithdrawsOpenLicenseDeclaration = .negated ∨
        (f.withdrawalSubmittedInWriting = .established ∧
          f.withdrawalAnnouncedByStateCouncilPatentAdministrationDepartment = .established ∧
          f.priorOpenLicensesUnaffectedByAnnouncedWithdrawal = .established)) := by
  unfold art50Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art50_paragraph2_negated_iff (f : Paragraph2Facts) :
    art50Paragraph2.expected f = .negated ↔
      (f.patenteeWithdrawsOpenLicenseDeclaration = .established ∧
        (f.withdrawalSubmittedInWriting = .negated ∨
          f.withdrawalAnnouncedByStateCouncilPatentAdministrationDepartment = .negated ∨
          f.priorOpenLicensesUnaffectedByAnnouncedWithdrawal = .negated)) := by
  unfold art50Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art50_paragraph2_edges :
    art50Paragraph2.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art50Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art50Paragraph2.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art50Paragraph2.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art50Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art50Paragraph2.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art50Paragraph2.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art50Paragraph1License.reading.source.provision.article.base,
        art50Paragraph1License.reading.source.provision.paragraph),
     (art50Paragraph1EvaluationReport.reading.source.provision.article.base,
        art50Paragraph1EvaluationReport.reading.source.provision.paragraph),
     (art50Paragraph2.reading.source.provision.article.base,
        art50Paragraph2.reading.source.provision.paragraph)] =
      [(50, "1"), (50, "1"), (50, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations
