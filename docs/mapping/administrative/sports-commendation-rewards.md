## 《体育法》第十三条：表彰和奖励

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十三条：国家对在体育事业发展中做出突出贡献的组织和个人，按照有关规定给予表彰和奖励。

模块 `CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`，命名空间 `CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（表彰奖励） | 组织和个人 ∧ 在体育事业发展中做出突出贡献 ∧ 按照有关规定 ∧ 给予表彰和奖励 → 第13条要求成立。 | `art13_commendation_and_rewards_iff`, `art13_commendation_and_rewards_negated_iff`, `art13_commendation_and_rewards_edges` |

**未纳入本模块。** “突出贡献”“有关规定”“表彰和奖励”的具体认定，均由外部规范或事实核定。

**适用说明。** 第13条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.CommendationAndRewards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.CommendationAndRewards.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-commendation-rewards.json`](../../../data/semantic_coverage/sports-commendation-rewards.json)。
