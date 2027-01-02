## 《集会游行示威法》第十八条：人民警察维持秩序与保障顺利进行

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第十八条：对于依法举行的集会、游行、示威，主管机关应当派出人民警察维持交通秩序和社会秩序，保障集会、游行、示威的顺利进行。

模块 `CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条（维持秩序与保障） | 依法举行集会、游行、示威 ∧ 主管机关派出人民警察 ∧ 维持交通秩序和社会秩序 ∧ 保障顺利进行 → 第18条要求成立。 | `art18_police_maintenance_iff`, `art18_police_maintenance_negated_iff`, `art18_police_maintenance_edges` |

**未纳入本模块。** 依法举行、派出人民警察、维持秩序与保障顺利进行的认定，均由外部事实或有权解释核定。

**适用说明。** 第18条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.PoliceMaintenanceAndProtection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PoliceMaintenanceAndProtection.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-police-maintenance.json`](../../../data/semantic_coverage/assembly-police-maintenance.json)。
