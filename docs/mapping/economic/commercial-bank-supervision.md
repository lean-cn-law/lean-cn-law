## 商业银行法：接管（非重叠部分）与行政责任

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankSupervision.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankSupervision.lean)，覆盖第 65、67、68、74、75、76、77、78、80、81 条。违法所得数额、情节是否特别严重、是否逾期不改正、是否构成犯罪及个案裁量由主管机关、司法机关或外部事实核定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankSupervision`，命名空间 `CnLaw.Semantics.CommercialBankSupervision`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 65 条，接管决定载明被接管银行名称、接管理由、接管组织、接管期限四项 | `decisionItemCount` | `takeover_decision_four_items` |
| 第 67 条，接管延期由国务院银行业监督管理机构决定，最长不得超过二年 | `takeoverMaxYears`、`takeoverWithin` | `takeover_max_two_years`、`takeover_within_iff`、`takeover_boundary_witnesses`、`takeover_within_monotone` |
| 第 68 条，接管终止法定情形共三项：（一）期限或延期届满；（二）届满前恢复正常经营能力；（三）届满前被合并或依法宣告破产 | `terminationGroundCount` | `three_termination_grounds`、`termination_grounds_positive` |
| 第 74、76 条，没收违法所得；违法所得五十万元以上按一倍至五倍罚款，没有违法所得或不足五十万元处五十万元以上二百万元以下罚款（以分为单位） | `illegalGainThreshold`、`penaltyMultiplier`、`penaltyRange`、`illegalGainsConfiscated` | `illegal_gain_threshold`、`penalty_multiplier_value`、`penalty_range_fixed`、`penalty_range_multiple`、`penalty_range_nonempty`、`penalty_floor_monotone`、`penalty_ceiling_monotone`、`penalty_boundary_witnesses`、`illegal_gains_confiscated_required` |
| 第 75、77 条，处二十万元以上五十万元以下定额罚款（以分为单位） | `simpleFine` | `simple_fine_range`、`simple_fine_nonempty` |
| 第 74 至 77 条，银监会直接责令改正、处罚并可直接责令停业整顿或吊销许可证；人民银行直接处罚，但停业整顿或吊销许可证仅可建议银监会；须情节特别严重或逾期不改正；构成犯罪追究刑责 | `cbircDirectPenalties`、`pbocDirectPenalties`、`cbircMayOrderSuspensionOrRevocation`、`pbocMayOnlyRecommendSuspensionOrRevocation`、`seriousOrOverdueRequired`、`criminalLiabilityIfCrime` | `article74_77_authority_allocation` |
| 第 78 条，对第 73 至 77 条情形直接负责的董事、高级管理人员和其他直接责任人员给予纪律处分 | `staffDisciplineRequired` | `staff_discipline_required` |
| 第 80 条，未按规定向银监会或人民银行报送文件资料，由对应机关责令改正，逾期不改正才处十万元以上三十万元以下罚款（以分为单位） | `overdueNotCorrectedRequired`、`cbircReportingPenalty`、`pbocReportingPenalty`、`reportingFine`、`reportingFineApplies` | `reporting_fine_range`、`reporting_fine_nonempty`、`article80_reporting_penalties`、`reporting_fine_requires_overdue`、`reporting_fine_applies_iff`、`reporting_fine_applies_witnesses` |
| 第 81 条，擅自设立商业银行或非法吸收、变相吸收公众存款构成犯罪的追究刑责并由银监会取缔；伪造、变造、转让经营许可证构成犯罪的追究刑责 | `unlicensedEstablishmentLiabilityIfCrime`、`unlawfulDepositTakingLiabilityIfCrime`、`cbircBansIllegalEntity`、`licenseForgeryCriminalIfCrime` | `article81_liability_routes` |

**边界与解释空白**　第 68 条按法条明列（一）（二）（三）三项接管终止情形，计数改为 3，原“两项”定理已更名为 `three_termination_grounds`。金额字段一律以“分”为单位：五十万元为 50,000,000 分、二百万元为 200,000,000 分、二十万元为 20,000,000 分、十万元为 10,000,000 分、三十万元为 30,000,000 分；违法所得恰为五十万元时进入倍数罚款区间，`penalty_boundary_witnesses` 覆盖 0、49,999,999、50,000,000、50,000,001 分四个边界。第 74、75 条由银监会直接处罚并可责令停业整顿或吊销许可证；第 76、77 条由人民银行责令改正并处罚款，但停业整顿或吊销许可证仅得建议银监会；第 80 条须逾期不改正才可处罚款，且银监会与人民银行按报送对象分别管辖，`reporting_fine_applies_iff` 与 `reporting_fine_applies_witnesses` 证明未逾期时不得罚款；第 78、81 条分别补入纪律处分与刑事责任路径。与主干分工：第 64、66、69 至 72 条由既有 `TakeoverAndExit` 模块深度核验，第 73 条第 2 款、第 79 条由 `CommercialBankFines` 核验，第 82、83 条由既有 `Liability` 核验，本模块均已移除、不重复建模或登记。特定罚款条文、个案责任认定、停业整顿与吊销许可证的裁量由主管机关或司法机关认定，不登记为立法缺陷。
