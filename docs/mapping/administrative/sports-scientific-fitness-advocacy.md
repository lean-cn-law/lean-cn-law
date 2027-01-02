## 《体育法》第十七条：科学健身理念

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十七条：国家倡导公民树立和践行科学健身理念，主动学习健身知识，积极参加健身活动。

模块 `CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`，命名空间 `CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（科学健身倡导） | 树立和践行科学健身理念 ∧ 主动学习健身知识 ∧ 积极参加健身活动 → 第17条要求成立。 | `art17_scientific_fitness_advocacy_iff`, `art17_scientific_fitness_advocacy_negated_iff`, `art17_scientific_fitness_advocacy_edges` |

**未纳入本模块。** “科学健身理念”“健身知识”“健身活动”的具体认定，均由外部规范或事实核定。

**适用说明。** 第17条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-scientific-fitness-advocacy.json`](../../../data/semantic_coverage/sports-scientific-fitness-advocacy.json)。
