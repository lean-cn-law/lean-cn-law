## 《体育法》第三十七条：青少年体育培训服务的引导和规范

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十七条：体育行政部门会同有关部门引导和规范企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。

模块 `CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`，命名空间 `CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条（体育培训引导规范） | 体育行政部门会同有关部门引导和规范 ∧ 企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务 → 第37条要求成立。 | `art37_youth_sports_training_regulation_iff`, `art37_youth_sports_training_regulation_negated_iff`, `art37_youth_sports_training_regulation_edges` |

**未纳入本模块。** 引导和规范及体育培训服务的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第37条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-youth-training-regulation.json`](../../../data/semantic_coverage/sports-youth-training-regulation.json)。
