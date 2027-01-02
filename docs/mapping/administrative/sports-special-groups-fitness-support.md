## 《体育法》第二十三条：特殊群体参加全民健身活动的关心与保障

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十三条：全社会应当关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。各级人民政府应当采取措施，为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。

模块 `CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`，命名空间 `CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条（特殊群体保障） | 全社会关心和支持特殊群体参加全民健身活动 ∧ 各级人民政府采取措施 ∧ 为特殊群体安全参加健身活动提供便利和保障 → 第23条要求成立。 | `art23_special_groups_fitness_support_iff`, `art23_special_groups_fitness_support_negated_iff`, `art23_special_groups_fitness_support_edges` |

**未纳入本模块。** 关心、支持、措施、便利与保障的具体认定，均由外部规范或事实核定。

**适用说明。** 第23条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-special-groups-fitness-support.json`](../../../data/semantic_coverage/sports-special-groups-fitness-support.json)。
