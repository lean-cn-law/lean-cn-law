## 《体育法》第四十四条：运动员文化教育权利与义务教育保障

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四十四条：国家依法保障运动员接受文化教育的权利。体育行政部门、教育行政部门应当保障处于义务教育阶段的运动员完成义务教育。

模块 `CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`，命名空间 `CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第44条第1款 | 国家依法保障运动员接受文化教育的权利 → 第44条要求成立。 | `art44_athlete_education_rights_iff`, `art44_athlete_education_rights_negated_iff`, `art44_athlete_education_rights_edges` |
| 第44条第2款（supporting） | 体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育；条号款号由定理固定。 | `art44_athlete_education_rights_iff`, `art44_supporting_provision` |

**未纳入本模块。** 文化教育权利与义务教育保障的具体认定，均由外部规范或事实核定。

**适用说明。** 第44条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteEducationRights.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第044条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-athlete-education-rights.json`](../../../data/semantic_coverage/sports-athlete-education-rights.json)。
