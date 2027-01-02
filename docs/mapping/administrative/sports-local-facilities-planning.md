## 《体育法》第八十一条：地方统筹配置体育场地设施

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十一条：县级以上地方人民政府应当按照国家有关规定，根据本行政区域经济社会发展水平、人口结构、环境条件以及体育事业发展需要，统筹兼顾，优化配置各级各类体育场地设施，优先保障全民健身体育场地设施的建设和配置。

模块 `CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`，命名空间 `CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第81条（场地规划配置） | 县级以上地方政府按规定 ∧ 根据经济社会人口环境与体育需要 ∧ 统筹兼顾 ∧ 优化配置各级各类场地设施 ∧ 优先保障全民健身场地建设和配置 → 第81条要求成立。 | `art81_local_sports_facilities_planning_iff`, `art81_local_sports_facilities_planning_negated_iff`, `art81_local_sports_facilities_planning_edges` |

**未纳入本模块。** 规划因素、统筹优化与优先保障的具体认定，均由外部规范或事实核定。

**适用说明。** 第81条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalSportsFacilitiesPlanning.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第081条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-local-facilities-planning.json`](../../../data/semantic_coverage/sports-local-facilities-planning.json)。
