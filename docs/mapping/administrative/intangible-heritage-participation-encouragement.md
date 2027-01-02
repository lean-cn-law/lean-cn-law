## 《非物质文化遗产法》第九条：鼓励和支持社会参与

《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）第九条：国家鼓励和支持公民、法人和其他组织参与非物质文化遗产保护工作。

模块 `CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`，命名空间 `CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`。与既有 `IntangibleHeritage` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条（社会参与鼓励） | 国家鼓励和支持公民、法人和其他组织参与保护工作 → 第9条要求成立。 | `art9_participation_encouragement_iff`, `art9_participation_encouragement_negated_iff`, `art9_participation_encouragement_edges` |

**未纳入本模块。** 鼓励支持举措及参与行为的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第9条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ParticipationEncouragement.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_056/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/intangible-heritage-participation-encouragement.json`](../../../data/semantic_coverage/intangible-heritage-participation-encouragement.json)。
