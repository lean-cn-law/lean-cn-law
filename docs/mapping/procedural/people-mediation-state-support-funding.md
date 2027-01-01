## 《人民调解法》第六条：国家鼓励支持与地方经费保障、表彰奖励

《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）第六条规定国家鼓励和支持人民调解工作，县级以上地方人民政府对所需经费给予必要支持和保障，并对有突出贡献的人民调解委员会和人民调解员按国家规定给予表彰奖励。

模块 `CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`，命名空间 `CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`。与既有 `PeopleMediation` 模块不重复。采用集中版本族 `mediationFamily`（`.enacted2010`）。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第一句（鼓励支持） | 国家鼓励和支持人民调解工作 → 要求成立。 | `art6_state_encouragement_iff`, `art6_state_encouragement_negated_iff`, `art6_state_encouragement_edges` |
| 第6条第二句前段（经费保障） | 县级以上地方人民政府对所需经费给予必要支持和保障 → 要求成立。 | `art6_funding_support_iff`, `art6_funding_support_negated_iff`, `art6_funding_support_edges` |
| 第6条第二句后段（表彰奖励） | 对有突出贡献的委员会和调解员按国家规定给予表彰奖励 → 要求成立。 | `art6_commendation_iff`, `art6_commendation_negated_iff`, `art6_commendation_edges` |

**未纳入本模块。** 鼓励支持行为、经费保障及突出贡献表彰奖励的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句及分段建模，共用第6条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_09_009/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/people-mediation-state-support-funding.json`](../../../data/semantic_coverage/people-mediation-state-support-funding.json)。
