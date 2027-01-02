## 商业银行法：股份变更与购买审批门槛

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankEntry.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankEntry.lean)，覆盖第 24 条第 1 款第(5)项与第 28 条。持股额、资本总额或股份总额、是否为正分母及审批程序均属外部核定事实。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankEntry`，命名空间 `CnLaw.Semantics.CommercialBankEntry`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 24 条第 1 款第(5)项，变更持有资本总额或者股份总额百分之五以上的股东须经国务院银行业监督管理机构批准；分母为零返回未定，不判达标 | `shareChangePercent`、`changeTrigger` | `share_change_percent_value`、`change_iff`、`change_false_iff`、`change_zero_denominator`、`change_zero_denominator_not_true`、`change_monotone_shares`、`change_boundary_witnesses` |
| 第 28 条，任何单位和个人购买商业银行股份总额百分之五以上须事先经批准；分母为零返回未定，不判达标 | `shareholdingPercent`、`shareholdingTrigger` | `shareholding_percent_value`、`shareholding_iff`、`shareholding_false_iff`、`shareholding_zero_denominator`、`shareholding_zero_denominator_not_true`、`shareholding_monotone_shares`、`shareholding_boundary_witnesses`、`change_and_shareholding_agree` |

**边界与解释空白**　“百分之五以上”含本数：分母为正时以 `5 * total ≤ 100 * shares` 精确比较，5/100 返回 `some true`，4/100、5/101、0/100 返回 `some false`；分母为零（0/0、1/0）不能形成比例，返回 `none`，`shareholding_zero_denominator`、`change_zero_denominator` 与 `*_not_true` 定理证明不会误判为达标。全称定理仅在 `0 < total` 的有效分母前提下给出 `some true ↔ 5 * total ≤ 100 * shares`，正分母 `shareholding_false_iff`、`change_false_iff` 同时刻画明确不达标，与第 15 条第 5 项的三态处理一致。与主干分工：主干 `BranchLicensing` 核验第 24 条第 1 款第(3)项迁址审批，本模块显式 `import` 该模块，增量登记第(5)项与第 28 条的股权比例门槛及零分母防护；第 11 至 16、19、23 条已由主干 `Establishment`、`BranchLicensing` 深度核验，本模块不再建模或登记。具体审批程序待监管细则填补，不登记为立法缺陷。
