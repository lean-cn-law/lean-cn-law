## 董事的缓刑考验期尚未结束，任职判断在何时改变？

模块和命名空间为 `CnLaw.Findings.CompanyProbationWindow`。[复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/4208)和[前次法学分析](../../topics/civil-commercial/company-director-qualification-and-buyback.md)认为考验期内也禁任。[现有公历模型](../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean)从期满日算两年。[本次比较](../../../CnLaw/Findings/CompanyProbationWindow.lean)把前一意见保留为待核候选，复用原有公历模型检验何时出现差异。

### 一份判决，五个日期

假设职务侵占案判决于 2024 年 9 月 1 日确定，文书记载考验期于 2028 年 8 月 31 日期满。缓刑未撤销，其他禁任事由均已排除。下表只问第 178 条模型有无给出禁任结果。未命中不能据此认定具备任职资格。

| 核查日 | 原公历模型 | 加入考验期内禁任意见 |
| --- | --- | --- |
| 2024 年 8 月 31 日 | 判决尚未确定，超出本次比较 | 同左 |
| 2024 年 9 月 1 日至 2028 年 8 月 30 日 | 未命中 | 禁任 |
| 2028 年 8 月 31 日 | 禁任 | 禁任 |
| 2030 年 8 月 31 日 | 禁任 | 禁任 |
| 2030 年 9 月 1 日 | 未命中 | 未命中 |

[《公司法》第 178 条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)（2023 年修订，2024 年 7 月 1 日施行）第 1 款第 2 项写明考验期满后的期间。第 2 款检验当日违反禁任规定的选举、委派或聘任。第 3 款另核任职期间出现事由时的解除义务。两项后果分情景读取，当日禁任不追溯宣告更早的任命无效。

[《刑法》第 72、73、76、77 条](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250311_1958931.html)区分判决确定、考验期、顺利期满和撤销。原帖主张从宣告日禁任。本次从判决确定日起比较，更早的区间另查。五年期只输入独立事由，缓刑顺利期满时不虚设实刑执行期满日。

[初筛函数](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean)按整数年计算，已排除起点加二。[现有公历模型](../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean)以闭区间处理“未逾二年”，包含第二周年当日。两列沿用同一公历端点，只改变期满前的读法。周年当日的法律评价仍可单独复核。

### 可检验的区别

| 条件与效果 | 证明 |
| --- | --- |
| 新法施行后或当日判决确定，核查日不早于确定日。核对日期合法性、先后次序、所列犯罪、缓刑及未撤销。事实不明与明确排除分开，两者均不输出比较结果 | `valid_dates_iff`, `scope_iff`, `pending_scope_iff`, `no_result_iff` |
| 比较域内，只有期满前且原模型尚未确认禁任，两列才有差异。原有其他事由已经足以禁任时结果相同。期满日及以后结果始终相同 | `difference_iff`, `masked`, `post_term` |
| 期满前，候选解释对当日拟任命的判断与任中解除分开。解除义务新增成立还须核实任中出现事由 | `during`, `removal_change_iff` |
| 判决确定日和前一日、期满日和前一日、第二周年和次日、无效日期、撤销、其他事由对照。候选解释不进入现行规则集 | `change_at_finality`, `second_anniversary`, `controls`, `candidate_not_current` |
