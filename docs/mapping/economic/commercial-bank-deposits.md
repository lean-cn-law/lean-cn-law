## 商业银行法：存款人保护与存款业务规则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankDeposits.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankDeposits.lean)，覆盖第 29、30、31、32、33、56、58 条。存款利率上下限、准备金比例、是否具备法定例外、实际存款与实缴金额均由主管机关规定或由外部事实核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankDeposits`，命名空间 `CnLaw.Semantics.CommercialBankDeposits`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 29 条第 1 款，个人储蓄存款四项原则（存款自愿、取款自由、存款有息、为存款人保密） | `voluntary`、`withdrawalFree`、`interestBearing`、`confidentiality` | `voluntary_principle`、`withdrawal_free_principle`、`interest_bearing_principle`、`confidentiality_principle`、`four_deposit_principles` |
| 第 29 条第 2 款、第 30 条，个人储蓄与单位存款的查询、冻结、扣划三类法定例外结构 | `personalQueryAllowed`、`personalFreezeAllowed`、`personalDeductAllowed`、`unitQueryAllowed`、`unitFreezeAllowed`、`unitDeductAllowed` 及相关需要法律/法规的字段 | `personal_query_iff`、`personal_freeze_iff`、`personal_deduct_iff`、`personal_no_law_no_query`、`personal_no_law_no_freeze`、`personal_no_law_no_deduct`、`unit_query_iff`、`unit_query_by_law`、`unit_query_by_regulation`、`unit_query_neither`、`unit_freeze_iff`、`unit_freeze_needs_law`、`unit_no_law_no_freeze`、`unit_deduct_iff`、`unit_deduct_needs_law`、`unit_no_law_no_deduct`、`unit_deduct_by_law`、`unit_query_exception_strictly_wider_than_freeze` |
| 第 31 条，存款利率须落在中国人民银行规定的上下限内 | `rateBounded`、`rateInBounds`、`rateIntervalValid` | `rate_in_bounds_iff`、`rate_interval_valid_iff`、`rate_lower_endpoint`、`rate_upper_endpoint`、`rate_below_rejected`、`rate_above_rejected`、`rate_bounded_directive`、`rate_witnesses` |
| 第 32 条，仅按给定比例精确核验向中国人民银行交存的存款准备金是否足额；备付金是否留足另核 | `reserveRequired`、`reserveRequiredScaled`、`reserveOk` | `reserve_required_directive`、`reserve_required_scaled_formula`、`reserve_ok_iff`、`reserve_ok_monotone_paid`、`reserve_monotone_deposits`、`reserve_shortfall_rejected`、`reserve_boundary_witnesses`、`reserve_999_10_99_rejected` |
| 第 33 条，存款本息支付义务 | `paymentDue`、`fullyPaid` | `payment_due_directive`、`fully_paid_iff`、`full_payment_sufficient`、`overpayment_sufficient`、`underpayment_insufficient`、`payment_monotone` |
| 第 56 条，每一会计年度终了三个月内公布上一年度经营业绩和审计报告 | `reportDueMonths`、`reportWithin` | `report_due_months`、`report_within_iff`、`report_deadline_boundary`、`report_within_monotone` |
| 第 58 条，会计年度自公历 1 月 1 日至 12 月 31 日 | `accountingYearStartMonth`、`accountingYearEndMonth`、`accountingYearDays` | `accounting_year_start`、`accounting_year_end`、`common_year_days`、`leap_year_days`、`accounting_year_positive`、`accounting_year_month_span` |

**边界与解释空白**　第 30 条对单位存款分别建模查询、冻结、扣划：查询的例外为“法律、行政法规”，冻结与扣划的例外仅为“法律”。`unit_query_exception_strictly_wider_than_freeze` 不仅给出算例，还全称证明凡冻结或扣划允许者查询必允许，并在同一事实（无法律、有行政法规）上得出查询允许而冻结、扣划均不允许，因而查询例外严格宽于冻结与扣划；常真冻结函数不能满足该定理的分离支。

第 32 条规定交存存款准备金和留足备付金两项义务。存款准备金比例依中国人民银行的规定由外部核定。模型仅以 `deposits * percent ≤ paid * 100` 交叉相乘核验存款准备金交存额，不作整数除法截断：存款额为 999、比例为 10% 时，应缴 99.9，实缴 99 不足，实缴 100 达标。留足备付金的要求本批未建模，须另行核定。

第 31 条只核验利率上下限，不核验公告；第 33 条只核验本息支付金额，不判定拖延或拒付。第 56 条仅核验公布期限，“三个月内”含第三个月；第 58 条核验起止月份及平年、闰年天数。第 56、58 条仅由本模块登记与证明，`CommercialBankGovernance` 不再定义年报期限或会计年度天数字段，避免重复证明。开放口径待监管细则与中国人民银行规定填补，不登记为立法缺陷。
