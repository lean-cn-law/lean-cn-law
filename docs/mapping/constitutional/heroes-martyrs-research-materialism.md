## 《英雄烈士保护法》第十五条：鼓励支持英雄烈士事迹精神研究与唯物史观指导

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十五条规定国家鼓励和支持开展对英雄烈士事迹和精神的研究，以辩证唯物主义和历史唯物主义为指导认识和记述历史。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第15条（研究与唯物史观） | 鼓励支持研究 ∧ 唯物史观指导认识和记述历史 → 第15条要求成立。 | `art15_research_and_historical_materialism_iff`, `art15_research_and_historical_materialism_negated_iff`, `art15_research_and_historical_materialism_edges` |

**未纳入本模块。** 鼓励支持研究及唯物史观指导的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第15条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ResearchAndHistoricalMaterialism`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ResearchAndHistoricalMaterialism.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第015条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-research-materialism.json`](../../../data/semantic_coverage/heroes-martyrs-research-materialism.json)。
