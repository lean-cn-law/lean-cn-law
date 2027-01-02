## 商业银行法：治理、监事会与财务会计监督规则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankGovernance.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankGovernance.lean)，覆盖第 4、17、18、22 条第 2 款、27、54、55、57、59、60、61、62、63 条。任职禁止事由是否成立、会计资料是否真实完整、检查证件是否合法等由外部核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankGovernance`，命名空间 `CnLaw.Semantics.CommercialBankGovernance`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 4 条，经营原则与自主经营、自负盈亏、自我约束、自担风险 | `principleCount`、`autonomyCount` | `three_operating_principles`、`four_autonomy_items` |
| 第 17、18 条，公司法适用、国有独资银行监事会与五项监督（信贷资产质量、资产负债比例、国有资产保值增值、高管违法及损害银行利益行为） | `companyLawApplies`、`stateOwnedSupervisoryBoard`、`supervisorDutyCount`、`supervisorSeniorConductOversight`、`supervisorBankInterestOversight` | `company_law_applies`、`state_owned_supervisory_board`、`supervisor_five_oversight_items`、`supervisor_covers_senior_conduct`、`supervisor_covers_bank_interest`、`supervisor_oversight_conjunction` |
| 第 22 条第 2 款，分支机构不具有法人资格、民事责任由总行承担 | `branchNotLegalPerson`、`headOfficeBearsLiability` | `branch_not_legal_person`、`head_office_bears_liability`、`branch_liability_attaches_to_head` |
| 第 27 条，董事与高级管理人员任职禁止四项事由 | `disqualificationCount`、`directorQualified` | `four_disqualification_grounds`、`director_qualified_iff`、`disqualified_person_barred`、`qualified_person_allowed` |
| 第 54 条，依法及国家统一会计制度、银监会规定建立健全财务会计制度 | `financialAccountingSystemRequired`、`unifiedAccountingSystemApplied`、`regulatorAccountingRulesFollowed` | `article54_accounting_system` |
| 第 55 条，真实全面记录与年度财务会计报告、向三机关报送、禁止账外账 | `truthfulComprehensiveRecordsRequired`、`annualFinancialReportRequired`、`financialReportSubmissionRequired`、`offBookLedgerAllowed` | `article55_accounting_records`、`off_book_ledger_forbidden` |
| 第 57 条，提取呆账准备金、冲销呆账 | `badDebtReserveRequired`、`badDebtWriteOffRequired` | `article57_bad_debt_reserve` |
| 第 59 条，业务规则、风险管理与内部控制制度 | `businessRulesRequired`、`riskControlRequired` | `article59_business_and_risk_rules`、`risk_control_required` |
| 第 60 条，存款、贷款、结算、呆账稽核检查制度与对分支机构的经常性稽核 | `internalAuditRequired`、`branchOngoingAuditRequired` | `article60_audit_requirements`、`internal_audit_required` |
| 第 61 条，向银监会、人民银行报送资产负债表、利润表等三类报表资料 | `reportingToRegulatorAndPBOCRequired`、`requiredReportCount` | `article61_reporting_requirements`、`three_required_reports` |
| 第 62 条，现场检查出示合法证件、提供资料及人民银行检查权 | `inspectionCredentialRequired`、`inspectionProvidedInfoRequired`、`pbocInspectionAuthorized`、`inspectionValid` | `inspection_credential_required`、`inspection_valid_iff`、`inspection_without_credential_invalid`、`inspection_with_credential_valid`、`article62_inspection_powers` |
| 第 63 条，依法接受审计监督 | `auditSupervision` | `audit_supervision_required`、`supervisory_controls_conjunction` |

**边界与解释空白**　第 18 条监事会监督范围除前三项资产与保值增值事项外，明确补足“高级管理人员违反法律、行政法规或者章程的行为”与“损害银行利益的行为”两项，监督事项合计五项，不再以三项计数吞并后半句。与主干分工：主干 `BranchLicensing` 核验第 22 条第 1 款统一核算、统一调度资金、分级管理，本模块显式 `import` 该模块，仅增量核验第 22 条第 2 款非法人资格与总行民事责任；本模块不再包含第 22 条第 1 款统一核算的布尔字段。第 24 条不在本模块（第(5)项见 `CommercialBankEntry`，第(3)项见 `BranchLicensing`）；第 56 条年度报告三个月期限与第 58 条公历会计年度仅由 `CommercialBankDeposits` 登记和证明，本模块不定义相关字段与定理。第 54、57 条已补为可核验字段与定理，不再只作范围说明。任职禁止事由的事实认定、会计资料真实完整性与检查证件合法性由外部核定；第 59 至 61 条内部控制与报送具体口径、第 62 条检查监督范围待监管规则与个案事实填补，不登记为立法缺陷。
