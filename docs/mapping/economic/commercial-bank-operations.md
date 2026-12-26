## 商业银行法：设立申请、许可业务与营业规则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankOperations.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankOperations.lean)，覆盖第 7、14、15、16、20、21、25、26、44、45、48、49、52、53 条。申请是否齐备、期限是否遵守、工作人员行为是否落入禁止情形，均属事实认定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankOperations`，命名空间 `CnLaw.Semantics.CommercialBankOperations`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 7 条，贷前资信审查、担保与按期收回；担保要求与第 36 条但书衔接 | `creditReviewRequired`、`guaranteeRequired`、`repaymentProtected` | `credit_review_required`、`guarantee_and_repayment_protected`、`article7_obligations` |
| 第 14 条，设立申请材料三项、申请书四项记载 | `establishmentApplicationDocCount`、`applicationContentCount`、`applicationContentSufficient` | `establishment_application_docs`、`application_content_count`、`application_content_sufficient_iff`、`application_content_boundary`、`article14_reports_required`、`formal_application_required` |
| 第 15 条，正式申请材料八项、持有注册资本百分之五以上股东的资信证明；门槛按持有的注册资本额与注册资本总额（同单位）计算，注册资本总额为零时输出未定 `none` | `formalApplicationDocCount`、`majorShareholderPercent`、`majorShareholderDisclosureTrigger` | `formal_application_docs`、`major_shareholder_percent_value`、`major_shareholder_trigger_iff`、`major_shareholder_trigger_false_iff`、`major_shareholder_trigger_zero_denominator`、`major_shareholder_trigger_zero_denominator_not_true`、`major_shareholder_trigger_monotone`、`major_shareholder_boundary` |
| 第 16、21 条，经营许可证颁发与凭以登记 | `registrationAllowed`、`branchRegistrationAllowed` | `article16_license_chain`、`article21_branch_license_chain`、`license_issued_on_approval`、`registration_allowed_iff`、`branch_license_issued_on_approval`、`branch_registration_allowed_iff` |
| 第 20 条，分支机构申请材料六项、最近二年财务会计报告 | `branchApplicationDocCount`、`branchFinancialReportYears`、`branchFinancialYearsSufficient` | `branch_application_docs`、`branch_application_content_count`、`branch_financial_report_years`、`branch_financial_years_iff`、`branch_financial_years_boundary` |
| 第 25 条，分立、合并适用公司法并须监管审批 | `splitMergerAllowed` | `article25_requirements`、`split_merger_allowed_iff`、`split_merger_boundary_witness` |
| 第 26 条，经营许可证五项禁止行为 | `licenseProhibitionCount`、`licenseUseAllowed` | `license_prohibition_count`、`license_prohibitions_all`、`license_use_allowed_iff`、`article26_use_requirements` |
| 第 44 条，结算按期兑现、禁止压单压票违规退票、期限规定公布 | `settlementOnTime`、`settlementDeadlinePublished` | `settlement_on_time_iff`、`settlement_on_time_monotone`、`settlement_on_time_boundary`、`settlement_conduct_requirements`、`settlement_deadline_rules_published` |
| 第 45 条，发行金融债券或到境外借款报批 | `bondIssueApprovalRequired`、`overseasBorrowingApprovalRequired` | `financing_approval_required`、`financing_allowed_iff` |
| 第 48 条，基本账户唯一、禁止以个人名义存储单位资金 | `maxBasicAccounts`、`basicAccountAllowed` | `max_basic_accounts_value`、`basic_account_allowed_iff`、`basic_account_boundary`、`article48_requirements` |
| 第 49 条，营业时间公告、营业时间内营业、不得擅自停业或缩短 | `hoursSatisfied` | `hours_satisfied_iff`、`hours_satisfied_boundary`、`hours_satisfied_monotone`、`business_hours_requirements` |
| 第 52、53 条，工作人员五项禁止与保密义务 | `staffProhibitionCount`、`staffComplianceRequired`、`stateSecretProtected`、`commercialSecretProtected` | `staff_prohibition_count`、`article52_prohibitions_all`、`staff_compliance_required`、`article52_conjunction`、`secret_type_count`、`article53_secret_protection`、`non_disclosure_required` |

解释空白：第 14、15、20 条“规定的其他文件、资料”与“符合要求”的审查口径、第 44 条“规定的期限”与“违反规定退票”、第 49 条“方便客户”均待细则或监管规则填补；第 7 条担保要求与第 36 条例外须合并理解；第 36 条信用贷款例外的审查评估、资信良好、确能偿还三项条件及允许免保与实际免保的区分，见本目录 [`commercial-bank-lending.md`](commercial-bank-lending.md) 中 `credit_exemption_allowed_iff`、`guarantee_required_iff`、`credit_exemption_actual_iff` 等定理。第 36 条例外由 `CommercialBankLending.lean` 覆盖，本模块不重复该定理。第 15 条第 5 项作为 `majorShareholderSource` 接入模型法源；`majorShareholderDisclosureTrigger` 的两个参数均按注册资本口径且同单位，第一个参数是该股东持有的注册资本额，第二个参数是注册资本总额；5% 含本数（`major_shareholder_boundary` 中 5/100 达标、4/100 与 5/101 未达标），注册资本总额为零时入口返回 `none`（未定），由 `major_shareholder_trigger_zero_denominator` 证明不判为达标。政策留白：申请材料清单与期限规则的具体化属监管规则设计，不计为立法缺陷。
