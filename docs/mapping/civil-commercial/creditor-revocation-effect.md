## 债权人没有撤销债务人的行为，就能认定行为有效吗？

模块 `CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation`，命名空间 `CnLaw.Semantics.CreditorRevocation`。

[《民法典》](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html)自 2021 年 1 月 1 日施行。[第 542 条](../../../corpus/civil_code_contracts.md)规定被撤销的行为自始没有法律约束力。只知道行为未被撤销，仍须查明其他效力事由。

[撤销效力模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/CreditorRevocation.lean)及其计算函数现在返回可选布尔值。调用方应保留下表中的两种输出。

| 已核定事实 | 第 542 条的输出 | 证明 |
| --- | --- | --- |
| 债务人影响债权实现的行为已被生效裁判撤销 | `some false`，自始没有法律约束力 | `art542_revoked_act_void_ab_initio` |
| 未撤销 | `none`，本条不判断约束力。任何输入都不会产生肯定约束力的输出 | `art542_effect_scope` |
| 未撤销，但行为人与相对人恶意串通损害债权人合法权益 | 本条仍不作判断。第 154 条确认无效，第 155 条确认自始没有法律约束力 | `art542_unrevoked_collusion` |
| 保持恶意串通已查明，只改变损害事实 | 损害成立、待核、已排除，分别对应第 154 条事由成立、待核、已排除 | `art542_collusion_controls` |
| 核对规则使用的原文 | 按版本、条号和款号核对第 538 至 542 条及合同编通则解释第 42、45 条 | `revocation_source_locations` |

[第 154、155 条](../../../corpus/civil_code_general.md)沿用[民事法律行为无效后果模型](civil-invalid-consequences.md)。即使排除了恶意串通损害他人合法权益这一事由，其他无效事由仍需另查。起诉、期间经过或具备撤销权要件本身均不足以填入“已撤销”。
