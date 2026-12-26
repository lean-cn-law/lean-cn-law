## 商业银行法：存款人保护与存款业务规则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankDeposits.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankDeposits.lean)，覆盖第 29、30、31、32、33、56、58 条。存款利率上下限、准备金比例、是否具备法定例外、实际存款与实缴金额均由主管机关规定或由外部事实核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankDeposits`，命名空间 `CnLaw.Semantics.CommercialBankDeposits`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 29 条，个人储蓄存款四项原则（存款自愿、取款自由、存款有息、为存款人保密） | `voluntary`、`withdrawalFree`、`interestBearing`、`confidentiality` | `voluntary_principle`、`withdrawal_free_principle`、`interest_bearing_principle`、`confidentiality_principle`、`four_deposit_principles` |
| 第 29 条第 2 款、第 30 条，个人储蓄与单位存款的查询、冻结、扣划法定例外结构 | `personalQueryAllowed`、`personalFreezeAllowed`、`personalDeductAllowed`、`unitQueryAllowed`、`unitFreezeAllowed`、`unitDeductAllowed` 及相关需要法律/法规的字段 | `personal_query_iff`、`personal_freeze_iff`、`personal_deduct_iff`、`personal_no_law_no_query`、`personal_no_law_no_freeze`、`personal_no_law_no_deduct`、`unit_query_iff`、`unit_query_by_law`、`unit_query_by_regulation`、`unit_query_neither`、`unit_freeze_needs_law`、`unit_no_law_no_freeze`、`unit_query_exception_strictly_wider_than_freeze` |
| 第 31 条，存款利率须落在中国人民银行规定的上下限内 | `rateBounded`、`rateInBounds`、`rateIntervalValid` | `rate_in_bounds_iff`、`rate_interval_valid_iff`、`rate_lower_endpoint`、`rate_upper_endpoint`、`rate_below_rejected`、`rate_above_rejected`、`rate_bounded_directive`、`rate_witnesses` |
| 第 32 条，存款准备金与备付金要求 | `reserveRequired`、`reserveFor`、`reserveOk` | `reserve_required_directive`、`reserve_formula`、`reserve_witnesses`、`reserve_monotone_deposits`、`reserve_ok_iff`、`reserve_ok_monotone`、`reserve_shortfall_rejected` |
| 第 33 条，存款本息支付义务 | `paymentDue`、`fullyPaid` | `payment_due_directive`、`fully_paid_iff`、`full_payment_sufficient`、`overpayment_sufficient`、`underpayment_insufficient`、`payment_monotone` |
| 第 56 条，每一会计年度终了三个月内公布上一年度经营业绩和审计报告 | `reportDueMonths`、`reportWithin` | `report_due_months`、`report_within_iff`、`report_deadline_boundary`、`report_within_monotone` |
| 第 58 条，会计年度自公历 1 月 1 日至 12 月 31 日 | `accountingYearStartMonth`、`accountingYearEndMonth`、`accountingYearDays` | `accounting_year_start`、`accounting_year_end`、`common_year_days`、`leap_year_days`、`accounting_year_positive`、`accounting_year_month_span` |

**边界与解释空白**　个人储蓄存款的查询、冻结、扣划仅以法律例外为界；单位存款的查询允许法律或行政法规例外，而冻结、扣划仍以法律为例外，模型以 `unit_query_exception_strictly_wider_than_freeze` 显式证明查询的法定例外范围严格宽于冻结。利率上下限的具体数值、准备金与备付金比例、报告期限内的具体时点均由主管机关规定或外部核定；报告期限“三个月内”按含本数上限处理。第 56、58 条与 `CommercialBankGovernance.lean` 的年报与会计年度条目存在条文交叉，各模块核验字段不同，不构成重复证明同一结论。开放口径待监管细则与中国人民银行规定填补，不登记为立法缺陷。
