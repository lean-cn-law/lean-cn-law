## 《体育法》第一百零一条：体育监督检查职责

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百零一条：县级以上人民政府体育行政部门和有关部门应当积极履行监督检查职责，发现违反本法规定行为的，应当及时做出处理。对不属于本部门主管事项的，应当及时书面通知并移交相关部门查处。

模块 `CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`，命名空间 `CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第101条（监督检查职责） | 积极履行监督检查职责 ∧ 发现违法行为及时处理 ∧ 对不属于本部门主管事项及时书面通知并移交 → 第101条要求成立。 | `art101_supervision_inspection_duties_iff`, `art101_supervision_inspection_duties_negated_iff`, `art101_supervision_inspection_duties_edges` |

**未纳入本模块。** 监督检查、处理与移交的具体认定，均由外部规范或事实核定。

**适用说明。** 第101条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SupervisionInspectionDuties.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第101条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-supervision-inspection-duties.json`](../../../data/semantic_coverage/sports-supervision-inspection-duties.json)。
