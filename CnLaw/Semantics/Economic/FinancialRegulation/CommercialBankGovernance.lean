import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Economic.FinancialRegulation.BranchLicensing

/-!
# 《中华人民共和国商业银行法》治理、监事会与财务会计、监督检查规则

本模块形式化第 4、17、18、22、27、54、55、57、59、60、61、62、63 条中主干第一批模块
未深度覆盖的治理与监督规则：经营原则与法人独立性；公司法适用与国有独资银行监事会五项监督
（含高级管理人员违法行为与损害银行利益行为）；分支机构不具有法人资格及总行承担民事责任；
董事与高级管理人员任职禁止四项事由；财务会计制度与统一会计制度；真实全面记录、年度报告
报送及禁止账外账；提取呆账准备金、冲销呆账；业务规则、风险管理与内部控制；稽核检查制度及
对分支机构的经常性稽核监督；向银监会、人民银行报送报表；现场检查出示合法证件与提供资料义务；
依法接受审计监督。

显式 `import` 既有模块并登记差异增量：
- 第 22 条：主干 `BranchLicensing` 核验第 22 条第 1 款统一核算、统一调度资金、分级管理；
  本模块增量核验第 22 条第 2 款分支机构不具有法人资格、民事责任由总行承担。

范围划分（不重复登记）：
- 第 24 条变更事项审批由本专题 `CommercialBankEntry`（第(5)项）与既有 `BranchLicensing`
  （第(3)项迁址）覆盖，本模块不再登记。
- 第 56 条年度报告三个月期限、第 58 条公历会计年度由本专题 `CommercialBankDeposits` 单独核验，
  本模块不再定义 `accountingYearDays` 等重复字段与定理。
- 第 11 至 16、19 至 21、23、53 条由既有 `Establishment`、`BranchLicensing`、
  `CustomerBusiness` 核验，本模块不重复。

事实认定（任职禁止事由是否成立、会计资料是否真实完整、检查证件是否合法）由外部核定。
-/

namespace CnLaw.Semantics.CommercialBankGovernance

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 54, "0"⟩
  quotation := "商业银行应当依照法律和国家统一的会计制度以及国务院银行业监督管理机构的有关规定，建立、健全本行的财务、会计制度。"

@[legal_model] structure GovernanceJudgments where
  principleCount : Nat
  autonomyCount : Nat
  companyLawApplies : Bool
  stateOwnedSupervisoryBoard : Bool
  supervisorDutyCount : Nat
  /-- 第 18 条第 2 款后半句：对高级管理人员违反法律、行政法规或者章程行为的监督。 -/
  supervisorSeniorConductOversight : Bool
  /-- 第 18 条第 2 款后半句：对损害银行利益行为的监督。 -/
  supervisorBankInterestOversight : Bool
  branchNotLegalPerson : Bool
  headOfficeBearsLiability : Bool
  disqualificationCount : Nat
  directorQualified : Bool → Bool
  financialAccountingSystemRequired : Bool
  unifiedAccountingSystemApplied : Bool
  regulatorAccountingRulesFollowed : Bool
  truthfulComprehensiveRecordsRequired : Bool
  annualFinancialReportRequired : Bool
  financialReportSubmissionRequired : Bool
  offBookLedgerAllowed : Bool
  badDebtReserveRequired : Bool
  badDebtWriteOffRequired : Bool
  businessRulesRequired : Bool
  riskControlRequired : Bool
  internalAuditRequired : Bool
  branchOngoingAuditRequired : Bool
  reportingToRegulatorAndPBOCRequired : Bool
  requiredReportCount : Nat
  inspectionCredentialRequired : Bool
  inspectionProvidedInfoRequired : Bool
  pbocInspectionAuthorized : Bool
  inspectionValid : Bool → Bool
  auditSupervision : Bool

@[legal_model] def moduleJudgments : GovernanceJudgments where
  principleCount := 3
  autonomyCount := 4
  companyLawApplies := true
  stateOwnedSupervisoryBoard := true
  supervisorDutyCount := 5
  supervisorSeniorConductOversight := true
  supervisorBankInterestOversight := true
  branchNotLegalPerson := true
  headOfficeBearsLiability := true
  disqualificationCount := 4
  directorQualified := fun disqualified => !disqualified
  financialAccountingSystemRequired := true
  unifiedAccountingSystemApplied := true
  regulatorAccountingRulesFollowed := true
  truthfulComprehensiveRecordsRequired := true
  annualFinancialReportRequired := true
  financialReportSubmissionRequired := true
  offBookLedgerAllowed := false
  badDebtReserveRequired := true
  badDebtWriteOffRequired := true
  businessRulesRequired := true
  riskControlRequired := true
  internalAuditRequired := true
  branchOngoingAuditRequired := true
  reportingToRegulatorAndPBOCRequired := true
  requiredReportCount := 3
  inspectionCredentialRequired := true
  inspectionProvidedInfoRequired := true
  pbocInspectionAuthorized := true
  inspectionValid := fun credential => credential
  auditSupervision := true

@[legal_model] def statuteModel : LegalModel GovernanceJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "商业银行应依法建立健全财务会计制度，真实全面记录业务与财务状况，不得在法定会计账册外另立账册；应提取呆账准备金、冲销呆账；应建立业务规则、风险管理与内部控制，健全稽核检查制度并经常对分支机构稽核；向银监会、人民银行报送报表；接受检查时出示合法证件并提供资料；依法接受审计监督；分支机构不具有法人资格，其民事责任由总行承担；国有独资银行监事会监督五项事项。"
     scopeNote := "仅建模第 4、17、18、22(2)、27、54、55、57、59、60、61、62、63 条的组织治理、财务会计与监督结构；第 22(1) 由既有 BranchLicensing 核验，第 24、56、58 条不在本模块。具体任职资格、会计资料真实性、证件合法性由外部核定。"
     externalFacts := ["董事、高级管理人员是否存在第 27 条禁止情形、会计资料与业务合同的实际内容、检查证件是否合法有效、国家有关规定与监管规则的具体口径。"] },
   moduleJudgments⟩

/-! ## 第 4 条：经营原则与法人独立性 -/

theorem three_operating_principles : moduleJudgments.principleCount = 3 := rfl
theorem four_autonomy_items : moduleJudgments.autonomyCount = 4 := rfl

/-! ## 第 17、18 条：公司法适用与国有独资银行监事会五项监督 -/

theorem company_law_applies : moduleJudgments.companyLawApplies = true := rfl
theorem state_owned_supervisory_board : moduleJudgments.stateOwnedSupervisoryBoard = true := rfl
theorem supervisor_five_oversight_items : moduleJudgments.supervisorDutyCount = 5 := rfl
theorem supervisor_covers_senior_conduct : moduleJudgments.supervisorSeniorConductOversight = true := rfl
theorem supervisor_covers_bank_interest : moduleJudgments.supervisorBankInterestOversight = true := rfl

theorem supervisor_oversight_conjunction :
    moduleJudgments.supervisorDutyCount = 5 ∧
    moduleJudgments.supervisorSeniorConductOversight = true ∧
    moduleJudgments.supervisorBankInterestOversight = true := by
  decide

/-! ## 第 22 条第 2 款：分支机构非法人资格与总行责任 -/

theorem branch_not_legal_person : moduleJudgments.branchNotLegalPerson = true := rfl
theorem head_office_bears_liability : moduleJudgments.headOfficeBearsLiability = true := rfl

theorem branch_liability_attaches_to_head :
    moduleJudgments.branchNotLegalPerson = true ∧
    moduleJudgments.headOfficeBearsLiability = true := by
  decide

/-! ## 第 27 条：董事与高级管理人员任职禁止 -/

theorem four_disqualification_grounds : moduleJudgments.disqualificationCount = 4 := rfl

theorem director_qualified_iff (disqualified : Bool) :
    moduleJudgments.directorQualified disqualified = true ↔ disqualified = false := by
  cases disqualified <;> decide

theorem disqualified_person_barred : moduleJudgments.directorQualified true = false := rfl
theorem qualified_person_allowed : moduleJudgments.directorQualified false = true := rfl

/-! ## 第 54、55、57 条：财务会计制度、年度报告、禁止账外账与呆账准备 -/

theorem article54_accounting_system :
    moduleJudgments.financialAccountingSystemRequired = true ∧
    moduleJudgments.unifiedAccountingSystemApplied = true ∧
    moduleJudgments.regulatorAccountingRulesFollowed = true := by
  decide

theorem article55_accounting_records :
    moduleJudgments.truthfulComprehensiveRecordsRequired = true ∧
    moduleJudgments.annualFinancialReportRequired = true ∧
    moduleJudgments.financialReportSubmissionRequired = true ∧
    moduleJudgments.offBookLedgerAllowed = false := by
  decide

theorem off_book_ledger_forbidden : moduleJudgments.offBookLedgerAllowed = false := rfl

theorem article57_bad_debt_reserve :
    moduleJudgments.badDebtReserveRequired = true ∧
    moduleJudgments.badDebtWriteOffRequired = true := by
  decide

/-! ## 第 59、60、61 条：业务规则、风险控制、稽核与报送 -/

theorem article59_business_and_risk_rules :
    moduleJudgments.businessRulesRequired = true ∧
    moduleJudgments.riskControlRequired = true := by
  decide

theorem risk_control_required : moduleJudgments.riskControlRequired = true := rfl

theorem article60_audit_requirements :
    moduleJudgments.internalAuditRequired = true ∧
    moduleJudgments.branchOngoingAuditRequired = true := by
  decide

theorem internal_audit_required : moduleJudgments.internalAuditRequired = true := rfl

theorem article61_reporting_requirements :
    moduleJudgments.reportingToRegulatorAndPBOCRequired = true ∧
    moduleJudgments.requiredReportCount = 3 := by
  decide

theorem three_required_reports : moduleJudgments.requiredReportCount = 3 := rfl

theorem supervisory_controls_conjunction :
    moduleJudgments.riskControlRequired = true ∧
    moduleJudgments.internalAuditRequired = true ∧
    moduleJudgments.auditSupervision = true := by
  decide

/-! ## 第 62 条：检查监督出示证件、提供资料与人民银行检查权 -/

theorem inspection_credential_required : moduleJudgments.inspectionCredentialRequired = true := rfl

theorem inspection_valid_iff (credential : Bool) :
    moduleJudgments.inspectionValid credential = true ↔ credential = true := by
  simp [moduleJudgments]

theorem inspection_without_credential_invalid :
    moduleJudgments.inspectionValid false = false := rfl

theorem inspection_with_credential_valid :
    moduleJudgments.inspectionValid true = true := rfl

theorem article62_inspection_powers :
    moduleJudgments.inspectionCredentialRequired = true ∧
    moduleJudgments.inspectionProvidedInfoRequired = true ∧
    moduleJudgments.pbocInspectionAuthorized = true := by
  decide

/-! ## 第 63 条：审计监督 -/

theorem audit_supervision_required : moduleJudgments.auditSupervision = true := rfl

end CnLaw.Semantics.CommercialBankGovernance
