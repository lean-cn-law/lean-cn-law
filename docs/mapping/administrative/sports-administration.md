## 《体育法》第四条：体育行政管理体制

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第四条：国务院体育行政部门主管全国体育工作。国务院其他有关部门在各自的职责范围内管理相关体育工作。县级以上地方人民政府体育行政部门主管本行政区域内的体育工作。县级以上地方人民政府其他有关部门在各自的职责范围内管理相关体育工作。

模块 `CnLaw.Semantics.Administrative.Sports.Administration`，命名空间 `CnLaw.Semantics.Administrative.Sports.Administration`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第1款 | 国务院体育行政部门主管全国体育工作 ∧ 国务院其他有关部门在各自职责范围内管理相关体育工作 → 第4条要求成立。 | `art4_administration_iff`, `art4_administration_negated_iff`, `art4_administration_edges` |
| 第4条第2款（supporting） | 县级以上地方人民政府体育行政部门主管本行政区域内体育工作 ∧ 县级以上地方人民政府其他有关部门在各自职责范围内管理相关体育工作；条号款号由定理固定。 | `art4_administration_iff`, `art4_supporting_provision` |

**未纳入本模块。** 各部门职责范围及主管、管理关系的认定，均由外部规范或事实核定。

**适用说明。** 第4条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.Administration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Administration.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-administration.json`](../../../data/semantic_coverage/sports-administration.json)。
