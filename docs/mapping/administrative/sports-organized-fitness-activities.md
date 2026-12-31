## 《体育法》第二十一条：单位和群团组织组织全民健身活动

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十一条：国家机关、企业事业单位和工会、共产主义青年团、妇女联合会、残疾人联合会等群团组织应当根据各自特点，组织开展日常体育锻炼和各级各类体育运动会等全民健身活动。

模块 `CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`，命名空间 `CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条（单位与群团组织） | 属于指定单位或群团组织 ∧ 根据各自特点 ∧ 组织开展日常体育锻炼和各级各类体育运动会等全民健身活动 → 第21条要求成立。 | `art21_organized_fitness_activities_iff`, `art21_organized_fitness_activities_negated_iff`, `art21_organized_fitness_activities_edges` |

**未纳入本模块。** 主体范围、各自特点及活动形式的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第21条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.OrganizedFitnessActivities.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-organized-fitness-activities.json`](../../../data/semantic_coverage/sports-organized-fitness-activities.json)。
