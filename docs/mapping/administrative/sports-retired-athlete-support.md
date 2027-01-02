## 《体育法》第四十七条：退役运动员职业技能培训、社会保障与就业创业服务

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十七条：各级人民政府加强对退役运动员的职业技能培训和社会保障，为退役运动员就业、创业提供指导和服务。

模块 `CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`，命名空间 `CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第47条（退役运动员保障） | 各级人民政府加强职业技能培训和社会保障 ∧ 为就业、创业提供指导和服务 → 第47条要求成立。 | `art47_retired_athlete_support_iff`, `art47_retired_athlete_support_negated_iff`, `art47_retired_athlete_support_edges` |

**未纳入本模块。** 职业技能培训、社会保障与就业创业指导服务的具体认定，均由外部规范或事实核定。

**适用说明。** 第47条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RetiredAthleteSupport.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第047条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-retired-athlete-support.json`](../../../data/semantic_coverage/sports-retired-athlete-support.json)。
