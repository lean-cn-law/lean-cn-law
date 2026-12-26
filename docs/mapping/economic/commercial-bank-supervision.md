## 商业银行法：接管、终止与行政责任结构

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankSupervision.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankSupervision.lean)，覆盖第 64 至 72 条、第 74 至 83 条。是否发生信用危机、违法所得数额、情节是否特别严重等事实由主管机关或法院核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankSupervision`，命名空间 `CnLaw.Semantics.CommercialBankSupervision`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 64 条，信用危机或严重经营风险触发接管 | `takeoverAllowed` | `takeover_iff`、`takeover_requires_both` |
| 第 65 至 67 条，接管决定四项、债权债务不因接管变化、经营管理权移交及最长二年 | `decisionItemCount`、`debtPreserved`、`managementTransferred`、`takeoverMaxYears`、`takeoverWithin` | `takeover_decision_four_items`、`takeover_debt_preserved`、`takeover_management_transferred`、`takeover_max_two_years`、`takeover_within_iff`、`takeover_boundary_witnesses`、`takeover_within_monotone` |
| 第 68 条，接管终止事由两项 | `terminationGroundCount` | `two_termination_grounds` |
| 第 69 至 72 条，解散审批、撤销清算、破产宣告与终止原因三项 | `dissolutionApprovalRequired`、`liquidationOnRevocation`、`bankruptcyRegulatorConsent`、`terminationCauseCount` | `dissolution_approval_required`、`liquidation_on_revocation`、`bankruptcy_regulator_consent`、`three_termination_causes`、`exit_route_conjunction` |
| 第 74 至 83 条，违法所得五十万元以上倍数罚款、不足五十万元固定罚款、简单与报告情形定额区间及行政责任 | `illegalGainThreshold`、`penaltyMultiplier`、`penaltyRange`、`simpleFine`、`reportingFine`、`staffDisciplineRequired`、`stopBusinessAllowed`、`licenseRevocationAllowed` | `illegal_gain_threshold`、`penalty_multiplier_value`、`penalty_range_fixed`、`penalty_range_multiple`、`penalty_range_nonempty`、`penalty_floor_monotone`、`penalty_ceiling_monotone`、`penalty_boundary_witnesses`、`simple_fine_range`、`reporting_fine_range`、`simple_fine_nonempty`、`reporting_fine_nonempty`、`staff_discipline_required`、`stop_business_permitted`、`license_revocation_permitted`、`administrative_remedies_conjunction` |

**边界与解释空白**　第 73 条第 2 款与第 79 条罚款幅度由 `CommercialBankFines.lean` 覆盖，本模块不重复。接管触发以信用危机与严重经营风险两项判断字段合取表达；违法所得的认定、是否情节特别严重、是否直接负责均属外部事实。罚款幅度按整数元计，违法所得恰为五十万元时进入倍数罚款区间。特定罚款条文、责令停业整顿与吊销许可证的个案裁量由主管机关认定，不登记为立法缺陷。
