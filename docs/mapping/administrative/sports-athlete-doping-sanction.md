## 《体育法》第一百一十七条：运动员违规使用兴奋剂的处理

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百一十七条：运动员违规使用兴奋剂的，由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。

模块 `CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`，命名空间 `CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第117条（运动员处理） | 运动员违规使用兴奋剂 ∧ 由体育社会组织、管理单位或赛事组织者作出处理 ∧ 处理为取消参赛资格、取消比赛成绩或者禁赛等 → 第117条要求成立。 | `art117_athlete_doping_sanction_iff`, `art117_athlete_doping_sanction_negated_iff`, `art117_athlete_doping_sanction_edges` |

**未纳入本模块。** 违规使用兴奋剂与处理措施的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第117条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteDopingSanction.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第117条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-athlete-doping-sanction.json`](../../../data/semantic_coverage/sports-athlete-doping-sanction.json)。
