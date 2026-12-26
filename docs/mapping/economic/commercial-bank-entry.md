## 商业银行法：设立、注册资本与准入阈值

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankEntry.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankEntry.lean)，覆盖第 2、11、12、13、19、23、24、28 条及第 3 条业务范围列举。机构类型、实缴资本、总行资本金与分支机构营运资金、停业是否具有正当理由、股份比例均属外部核定事实。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankEntry`，命名空间 `CnLaw.Semantics.CommercialBankEntry`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 13 条，注册资本三档最低限额（全国性十亿元、城市一亿元、农村五千万元）、实缴要求与监管调整下限 | `nationalFloor`、`cityFloor`、`ruralFloor`、`paidInRequired`、`adjustNotBelowFloor`、`eligible` | `national_floor_value`、`city_floor_value`、`rural_floor_value`、`rural_lt_city`、`city_lt_national`、`rural_lt_national`、`all_floors_positive`、`paid_in_required`、`adjustment_floor_guard`、`eligible_iff`、`eligible_monotone`、`eligible_antisymm`、`below_floor_rejected`、`national_boundary_witnesses`、`city_boundary_witnesses`、`rural_boundary_witnesses`、`national_eligible_implies_city_floor` |
| 第 2、11、12、19 条及第 3 条，商业银行定义、审批前置、设立条件五项与业务范围十四项 | `conditionCount`、`businessItemCount` | `five_establishment_conditions`、`fourteen_business_items`、`business_items_positive` |
| 第 19 条，分支机构设立审批与营运资金总额不超过总行资本金总额的百分之六十 | `branchApprovalRequired`、`branchFundsCapPercent`、`branchFundsOk` | `branch_approval_required`、`branch_cap_percent`、`branch_funds_ok_iff`、`branch_funds_monotone_total`、`branch_funds_monotone_funds`、`branch_funds_at_cap_ok`、`branch_funds_over_cap_rejected`、`branch_funds_zero_total`、`branch_funds_cap_witness` |
| 第 23 条第二款，两类吊销触发分别建模：取得营业执照后无正当理由**超过**六个月未开业（严格大于六个月，六个月本数不触发）；开业后**自行停业连续六个月以上**（含六个月本数）。`article23Source` 绑定该款原文，`months` 为已届满的完整月数 | `nonCommencementMonths`、`selfSuspensionMonths`、`nonCommencementTrigger`、`selfSuspensionTrigger` | `non_commencement_months_value`、`self_suspension_months_value`、`non_commencement_trigger_iff`、`self_suspension_trigger_iff`、`non_commencement_monotone`、`self_suspension_monotone`、`non_commencement_boundary_witnesses`、`self_suspension_boundary_witnesses`、`six_month_boundary_diverges` |
| 第 24、28 条，变更持有资本总额或股份总额百分之五以上、购买股份总额百分之五以上的事先审批触发 | `shareholdingPercent`、`shareChangePercent`、`shareholdingTrigger`、`changeTrigger` | `shareholding_percent_value`、`share_change_percent_value`、`shareholding_iff`、`change_iff`、`shareholding_monotone_shares`、`shareholding_boundary_witnesses`、`change_and_shareholding_agree` |

**边界与解释空白**　“正当事由”、机构类型实际归类、资本金总额口径及股份比例计算基数由主管机关认定；“百分之五以上”包含本数，按整数比例乘积关系比较，不处理四舍五入。第 11 条审批前置与第 19 条分支机构审批在此只以布尔阈值字段表达，不建模申请材料审查程序。第 23 条第二款的数值结论只判定两类已届满完整月数是否越过各自门槛，不代为认定未开业有无正当理由或停业是否自行、连续，也不判断吊销、公告程序；“超过六个月”与“六个月以上”已分列，不再共用同一个触发器。相关程序规则由 `CommercialBankOperations.lean` 覆盖；具体准入审查口径待监管细则填补，不登记为立法缺陷。
