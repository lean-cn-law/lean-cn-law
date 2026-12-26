## 商业银行法：治理、分支机构与财务会计规则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankGovernance.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankGovernance.lean)，覆盖第 4、17、18、22、24、27、54 至 63 条。董事及高级管理人员任职禁止事由是否成立、会计资料是否真实完整、检查是否出示合法证件等由外部核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankGovernance`，命名空间 `CnLaw.Semantics.CommercialBankGovernance`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 4 条，经营原则与自主经营、自负盈亏、自我约束、自担风险 | `principleCount`、`autonomyCount` | `three_operating_principles`、`four_autonomy_items` |
| 第 17、18 条，公司法适用、国有独资银行监事会与监事职责 | `companyLawApplies`、`stateOwnedSupervisoryBoard`、`supervisorDutyCount` | `company_law_applies`、`state_owned_supervisory_board`、`supervisor_three_duties` |
| 第 22 条，分支机构统一核算、非法人资格与总行责任承担 | `branchUnifiedAccounting`、`branchNotLegalPerson`、`headOfficeBearsLiability` | `branch_unified_accounting`、`branch_not_legal_person`、`head_office_bears_liability`、`branch_liability_attaches_to_head` |
| 第 24 条，变更事项七项与董事、高级管理人员变更审批 | `changeApprovalItemCount`、`directorChangeApproval` | `seven_change_items`、`director_change_approval`、`change_items_positive` |
| 第 27 条，董事与高级管理人员任职禁止四项事由 | `disqualificationCount`、`directorQualified` | `four_disqualification_grounds`、`director_qualified_iff`、`disqualified_person_barred`、`qualified_person_allowed` |
| 第 56 条，年度报告三个月内公布及经营业绩、审计报告两项内容 | `annualReportDueMonths`、`annualReportItems` | `annual_report_due_months`、`annual_report_two_items`、`annual_report_period_positive` |
| 第 55、58 条，禁止账外账与公历会计年度 | `offBookLedgerAllowed`、`accountingYearDays` | `off_book_ledger_forbidden`、`accounting_common_year`、`accounting_leap_year`、`accounting_year_positive`、`accounting_year_ge_common` |
| 第 59、60、61 条，风险控制、内部稽核与三项报送材料 | `riskControlRequired`、`internalAuditRequired`、`requiredReportCount` | `risk_control_required`、`internal_audit_required`、`three_required_reports`、`supervisory_controls_conjunction` |
| 第 62 条，监督检查出示合法证件 | `inspectionCredentialRequired`、`inspectionValid` | `inspection_credential_required`、`inspection_valid_iff`、`inspection_without_credential_invalid`、`inspection_with_credential_valid` |
| 第 63 条，依法接受审计监督 | `auditSupervision` | `audit_supervision_required` |

**边界与解释空白**　任职禁止事由的事实认定、会计资料真实完整性与检查证件的合法性由外部核定；本模块只核验规则结构与数量阈值。第 55、58 条与 `CommercialBankDeposits.lean` 的年报与会计年度条目交叉，各自核验字段不同。第 59 至 61 条的内部控制与报送具体口径、第 62 条检查监督范围待监管规则与个案事实填补，不登记为立法缺陷。
