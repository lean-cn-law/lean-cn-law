## 商业银行法：许可业务与营业规则（非重叠增量）

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankOperations.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankOperations.lean)，覆盖第 7、20、25、26、44、45、52 条。申请材料是否齐备、期限是否遵守、工作人员行为是否落入禁止情形，均属主管机关或外部事实认定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankOperations`，命名空间 `CnLaw.Semantics.CommercialBankOperations`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 7 条，贷前资信审查、担保与按期收回 | `creditReviewRequired`、`guaranteeRequired`、`repaymentProtected` | `credit_review_required`、`guarantee_and_repayment_protected`、`article7_obligations` |
| 第 20 条，分支机构申请材料六项（含第(2)项最近二年财务会计报告）；主干 `BranchLicensing` 另核第(5)项营业场所、安全防范措施与设施资料 | `branchApplicationDocCount`、`branchFinancialReportYears`、`branchFinancialYearsSufficient` | `branch_application_docs`、`branch_financial_report_years`、`branch_financial_years_iff`、`branch_financial_years_boundary`、`article20_documents_and_reports` |
| 第 25 条，分立、合并适用公司法并须监管审批 | `companyLawAppliesToSplitMerger`、`regulatorApprovalRequired`、`splitMergerAllowed` | `article25_requirements`、`split_merger_allowed_iff`、`split_merger_boundary_witness` |
| 第 26 条，经营许可证五项禁止行为及依法使用 | `licenseUseLawfulRequired`、`licenseProhibitionCount`、`forgeryProhibited`、`alterationProhibited`、`transferProhibited`、`leasingProhibited`、`lendingProhibited`、`licenseUseAllowed` | `license_prohibition_count`、`license_prohibitions_all`、`license_use_allowed_iff`、`article26_use_requirements` |
| 第 44 条，结算按期兑现、禁止压单压票违规退票、期限规定公布 | `settlementDeadlineHonored`、`billHoldingProhibited`、`illegalReturnProhibited`、`settlementDeadlinePublished`、`settlementOnTime` | `settlement_on_time_iff`、`settlement_on_time_monotone`、`settlement_on_time_boundary`、`settlement_conduct_requirements`、`settlement_deadline_rules_published` |
| 第 45 条，发行金融债券或到境外借款报批 | `bondIssueApprovalRequired`、`overseasBorrowingApprovalRequired`、`financingAllowed` | `financing_approval_required`、`financing_allowed_iff` |
| 第 52 条，工作人员五项禁止行为（含第(1)(2)(4)(5)项；主干 `CustomerBusiness` 另核第(3)项徇私放贷担保） | `staffComplianceRequired`、`staffProhibitionCount`、`briberyProhibited`、`misappropriationProhibited`、`favoritismLendingProhibited`、`outsideEmploymentProhibited`、`otherViolationProhibited` | `staff_prohibition_count`、`article52_prohibitions_all`、`staff_compliance_required`、`article52_conjunction` |

**边界与解释空白**　与主干分工：本模块显式 `import` `BranchLicensing` 与 `CustomerBusiness`。第 20 条增量核验六项申请材料总数与最近二年财务会计报告年限（2 年达标、1 年不足）；第 52 条增量核验五项禁止行为的完整列项，主干只核第(3)项徇私放贷担保。第 14、15、16、21、48、49、53 条已由主干 `Establishment`、`BranchLicensing`、`CustomerBusiness` 深度核验，本模块不再建模或登记；第 36 条担保例外由主干 `LendingChecks` 核验，本模块不重复。第 14、20 条“规定的其他文件、资料”与“符合要求”的审查口径、第 44 条“规定的期限”与“违反规定退票”、第 49 条“方便客户”均待细则或监管规则填补；第 7 条担保要求应与第 36 条但书合并理解。政策留白：申请材料清单与期限规则的具体化属监管规则设计，不登记为立法缺陷。
