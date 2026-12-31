## 《体育法》第四十三条：科学、文明训练与运动员身心健康

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十三条：国家加强体育训练科学技术研究、开发和应用，对运动员实行科学、文明的训练，维护运动员身心健康。

模块 `CnLaw.Semantics.Administrative.Sports.ScientificTraining`，命名空间 `CnLaw.Semantics.Administrative.Sports.ScientificTraining`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第43条（科学文明训练） | 加强体育训练科学技术研究、开发和应用 ∧ 对运动员实行科学、文明的训练 ∧ 维护运动员身心健康 → 第43条要求成立。 | `art43_scientific_training_iff`, `art43_scientific_training_negated_iff`, `art43_scientific_training_edges` |

**未纳入本模块。** 科技研究开发应用、科学文明训练与身心健康的具体认定，均由外部规范或事实核定。

**适用说明。** 第43条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ScientificTraining`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScientificTraining.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第043条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-scientific-training.json`](../../../data/semantic_coverage/sports-scientific-training.json)。
