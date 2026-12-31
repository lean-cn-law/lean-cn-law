## 《体育法》第八十二条：公共体育场地设施规划、程序与无障碍建设

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十二条：县级以上地方人民政府应当将本行政区域内公共体育场地设施的建设纳入国民经济和社会发展规划、国土空间规划，未经法定程序不得变更。公共体育场地设施的规划设计和竣工验收，应当征求本级人民政府体育行政部门意见。公共体育场地设施的设计和建设，应当符合国家无障碍环境建设要求，有效满足老年人、残疾人等特定群体的无障碍需求。

模块 `CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`，命名空间 `CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第82条第1款 | 纳入发展规划和国土空间规划 ∧ 未经法定程序不得变更 → 第82条要求成立。 | `art82_public_venues_planning_accessibility_iff`, `art82_public_venues_planning_accessibility_negated_iff`, `art82_public_venues_planning_accessibility_edges` |
| 第82条第2、3款（supporting） | 规划设计和竣工验收征求体育行政部门意见 ∧ 设计和建设符合国家无障碍环境建设要求 ∧ 满足特定群体无障碍需求；条号款号由定理固定。 | `art82_public_venues_planning_accessibility_iff`, `art82_supporting_provisions` |

**未纳入本模块。** 规划纳入、程序意见与无障碍建设要求的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第82条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第082条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-public-venues-accessibility.json`](../../../data/semantic_coverage/sports-public-venues-accessibility.json)。
