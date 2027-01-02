## 《体育法》第四十九条：运动员和运动队的选拔与组建

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十九条：代表国家和地方参加国际、国内重大体育赛事的运动员和运动队，应当按照公开、公平、择优的原则选拔和组建。运动员选拔和运动队组建办法由国务院体育行政部门规定。

模块 `CnLaw.Semantics.Administrative.Sports.AthleteSelection`，命名空间 `CnLaw.Semantics.Administrative.Sports.AthleteSelection`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第49条第1款 | 按照公开、公平、择优原则选拔和组建运动员和运动队 → 第49条要求成立。 | `art49_athlete_selection_iff`, `art49_athlete_selection_negated_iff`, `art49_athlete_selection_edges` |
| 第49条第2款（supporting） | 国务院体育行政部门规定运动员选拔和运动队组建办法；条号款号由定理固定。 | `art49_athlete_selection_iff`, `art49_supporting_provision` |

**未纳入本模块。** 公开、公平、择优原则及选拔组建办法的具体认定，均由外部规范或事实核定。

**适用说明。** 第49条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AthleteSelection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteSelection.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第049条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-athlete-selection.json`](../../../data/semantic_coverage/sports-athlete-selection.json)。
