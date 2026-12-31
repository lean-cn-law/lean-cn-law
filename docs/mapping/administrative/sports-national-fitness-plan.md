## 《体育法》第十八条：全民健身计划与工作协调机制

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第十八条：国家推行全民健身计划，制定和实施体育锻炼标准，定期开展公民体质监测和全民健身活动状况调查，开展科学健身指导工作。国家建立全民健身工作协调机制。县级以上人民政府应当定期组织有关部门对全民健身计划实施情况进行评估，并将评估情况向社会公开。

模块 `CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`，命名空间 `CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第1款 | 推行全民健身计划 ∧ 制定和实施体育锻炼标准 ∧ 定期开展公民体质监测和全民健身活动状况调查 ∧ 开展科学健身指导工作 → 第18条要求成立。 | `art18_national_fitness_plan_iff`, `art18_national_fitness_plan_negated_iff`, `art18_national_fitness_plan_edges` |
| 第18条第2款（supporting） | 建立全民健身工作协调机制；条号款号由定理固定。 | `art18_national_fitness_plan_iff`, `art18_supporting_provisions` |
| 第18条第3款（supporting） | 县级以上人民政府定期组织评估 ∧ 将评估情况向社会公开；条号款号由定理固定。 | `art18_national_fitness_plan_iff`, `art18_supporting_provisions` |

**未纳入本模块。** 体育锻炼标准、体质监测、评估与公开等具体认定，均由外部规范或事实核定。

**适用说明。** 第18条为七要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-national-fitness-plan.json`](../../../data/semantic_coverage/sports-national-fitness-plan.json)。
