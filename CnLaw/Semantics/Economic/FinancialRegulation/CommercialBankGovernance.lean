import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》治理、分支机构与财务会计规则

本模块形式化第 4、17、18、22、24、27、54、55、56、57、58、59、60、61、62、63 条
中的组织与治理结构：经营原则、公司与监事会适用、分支机构统一核算与总行责任、
重大变更事项审批、董事及高级管理人员任职禁止、财务会计制度的建立与报送、
禁止账外账、年度报告与会计年度、风险管理与稽核制度、监督检查出示证件义务、
审计监督。事实认定（任职禁止事由是否成立、会计资料是否真实完整）由外部核定。
-/

namespace CnLaw.Semantics.CommercialBankGovernance

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 56, "0"⟩
  quotation := "商业银行应当于每一会计年度终了三个月内，按照国务院银行业监督管理机构的规定，公布其上一年度的经营业绩和审计报告。"

@[legal_model] structure GovernanceJudgments where
  principleCount : Nat
  autonomyCount : Nat
  companyLawApplies : Bool
  stateOwnedSupervisoryBoard : Bool
  supervisorDutyCount : Nat
  branchUnifiedAccounting : Bool
  branchNotLegalPerson : Bool
  headOfficeBearsLiability : Bool
  changeApprovalItemCount : Nat
  directorChangeApproval : Bool
  disqualificationCount : Nat
  directorQualified : Bool → Bool
  annualReportDueMonths : Nat
  accountingYearDays : Bool → Nat
  offBookLedgerAllowed : Bool
  annualReportItems : Nat
  inspectionCredentialRequired : Bool
  inspectionValid : Bool → Bool
  auditSupervision : Bool
  riskControlRequired : Bool
  internalAuditRequired : Bool
  requiredReportCount : Nat

@[legal_model] def moduleJudgments : GovernanceJudgments where
  principleCount := 3
  autonomyCount := 4
  companyLawApplies := true
  stateOwnedSupervisoryBoard := true
  supervisorDutyCount := 3
  branchUnifiedAccounting := true
  branchNotLegalPerson := true
  headOfficeBearsLiability := true
  changeApprovalItemCount := 7
  directorChangeApproval := true
  disqualificationCount := 4
  directorQualified := fun disqualified => !disqualified
  annualReportDueMonths := 3
  accountingYearDays := fun leap => if leap then 366 else 365  -- time-period-approx-ok: 会计年度的日历日数按闰年标志精确建模（平年 365 日、闰年 366 日），并非将法定期限折算为固定日数；年度实际闰年属外部事实。
  offBookLedgerAllowed := false
  annualReportItems := 2
  inspectionCredentialRequired := true
  inspectionValid := fun credential => credential
  auditSupervision := true
  riskControlRequired := true
  internalAuditRequired := true
  requiredReportCount := 3

@[legal_model] def statuteModel : LegalModel GovernanceJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "商业银行应于每一会计年度终了三个月内按监管规定公布上一年度经营业绩和审计报告；分支机构的民事责任由总行承担，董事和高管任职须经审查，账外账禁止。"
     scopeNote := "仅建模第 4、17、18、22、24、27、54 至 63 条的组织治理与报告期间结构；具体任职资格与资料真实性由外部核定。"
     externalFacts := ["董事、高级管理人员是否存在第 27 条禁止情形、年度实际闰年、监管人员证件是否合法有效、会计资料与业务合同的实际内容。"] },
   moduleJudgments⟩

/-! ## 第 4 条：经营原则与法人独立性 -/

theorem three_operating_principles : moduleJudgments.principleCount = 3 := rfl
theorem four_autonomy_items : moduleJudgments.autonomyCount = 4 := rfl

/-! ## 第 17、18 条：公司法适用与国有独资监事会 -/

theorem company_law_applies : moduleJudgments.companyLawApplies = true := rfl
theorem state_owned_supervisory_board : moduleJudgments.stateOwnedSupervisoryBoard = true := rfl
theorem supervisor_three_duties : moduleJudgments.supervisorDutyCount = 3 := rfl

/-! ## 第 22 条：分支机构统一核算与总行责任 -/

theorem branch_unified_accounting : moduleJudgments.branchUnifiedAccounting = true := rfl
theorem branch_not_legal_person : moduleJudgments.branchNotLegalPerson = true := rfl
theorem head_office_bears_liability : moduleJudgments.headOfficeBearsLiability = true := rfl

theorem branch_liability_attaches_to_head :
    moduleJudgments.branchNotLegalPerson = true ∧ moduleJudgments.headOfficeBearsLiability = true := by
  decide

/-! ## 第 24 条：变更事项审批 -/

theorem seven_change_items : moduleJudgments.changeApprovalItemCount = 7 := rfl
theorem director_change_approval : moduleJudgments.directorChangeApproval = true := rfl
theorem change_items_positive : 0 < moduleJudgments.changeApprovalItemCount := by decide

/-! ## 第 27 条：董事与高级管理人员任职禁止 -/

theorem four_disqualification_grounds : moduleJudgments.disqualificationCount = 4 := rfl

theorem director_qualified_iff (disqualified : Bool) :
    moduleJudgments.directorQualified disqualified = true ↔ disqualified = false := by
  cases disqualified <;> decide

theorem disqualified_person_barred : moduleJudgments.directorQualified true = false := rfl
theorem qualified_person_allowed : moduleJudgments.directorQualified false = true := rfl

/-! ## 第 56 条：年度报告三个月期限 -/

theorem annual_report_due_months : moduleJudgments.annualReportDueMonths = 3 := rfl
theorem annual_report_two_items : moduleJudgments.annualReportItems = 2 := rfl

theorem annual_report_period_positive : 0 < moduleJudgments.annualReportDueMonths := by decide

/-! ## 第 55、58 条：账外账禁止与公历会计年度 -/

theorem off_book_ledger_forbidden : moduleJudgments.offBookLedgerAllowed = false := rfl
theorem accounting_common_year : moduleJudgments.accountingYearDays false = 365 := rfl
theorem accounting_leap_year : moduleJudgments.accountingYearDays true = 366 := rfl

theorem accounting_year_positive (leap : Bool) : 0 < moduleJudgments.accountingYearDays leap := by
  cases leap <;> decide

theorem accounting_year_ge_common (leap : Bool) :
    365 ≤ moduleJudgments.accountingYearDays leap := by
  cases leap <;> decide

/-! ## 第 59、60、61 条：风险控制、稽核与报送 -/

theorem risk_control_required : moduleJudgments.riskControlRequired = true := rfl
theorem internal_audit_required : moduleJudgments.internalAuditRequired = true := rfl
theorem three_required_reports : moduleJudgments.requiredReportCount = 3 := rfl

theorem supervisory_controls_conjunction :
    moduleJudgments.riskControlRequired = true ∧
    moduleJudgments.internalAuditRequired = true ∧
    moduleJudgments.auditSupervision = true := by
  decide

/-! ## 第 62 条：检查监督出示证件 -/

theorem inspection_credential_required : moduleJudgments.inspectionCredentialRequired = true := rfl

theorem inspection_valid_iff (credential : Bool) :
    moduleJudgments.inspectionValid credential = true ↔ credential = true := by
  simp [moduleJudgments]

theorem inspection_without_credential_invalid :
    moduleJudgments.inspectionValid false = false := rfl

theorem inspection_with_credential_valid :
    moduleJudgments.inspectionValid true = true := rfl

/-! ## 第 63 条：审计监督 -/

theorem audit_supervision_required : moduleJudgments.auditSupervision = true := rfl

end CnLaw.Semantics.CommercialBankGovernance
