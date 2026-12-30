## 《刑法》第九十五条：重伤的定义

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十五条：本法所称重伤，是指有下列情形之一的伤害：（一）使人肢体残废或者毁人容貌的；（二）使人丧失听觉、视觉或者其他器官机能的；（三）其他对于人身健康有重大伤害的。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalSeriousInjuryDefinition`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第95条（重伤） | 属于使人肢体残废或者毁人容貌、使人丧失听觉、视觉或者其他器官机能、其他对于人身健康有重大伤害情形之一的 → 属于重伤。 | `art95_serious_injury_iff`, `art95_serious_injury_negated_iff`, `art95_serious_injury_edges` |

**未纳入本模块。** “肢体残废或者毁人容貌”“丧失听觉、视觉或者其他器官机能”“其他对于人身健康有重大伤害”的认定，伤情鉴定标准的具体适用，均由外部规范或事实核定。

**适用说明。** 第95条重伤为三类情形择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第095条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-serious-injury-definition.json`](../../../data/semantic_coverage/criminal-serious-injury-definition.json)。
