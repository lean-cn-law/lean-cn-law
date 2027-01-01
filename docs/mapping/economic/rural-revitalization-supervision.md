## 《乡村振兴促进法》第七十二条：投入与资金的部门监督

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第七十二条：县级以上人民政府发展改革、财政、农业农村、审计等部门按照各自职责对农业农村投入优先保障机制落实情况、乡村振兴资金使用情况和绩效等实施监督。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.Supervision`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.Supervision`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第72条 | 监督优先保障机制落实情况 ∧ 监督资金使用情况 ∧ 监督资金绩效等 三类均成立 → 第72条要求成立。 | `art72_iff`, `art72_negated_iff`, `art72_edges` |

**未纳入本模块。** 监督主体（县级以上人民政府发展改革、财政、农业农村、审计等部门）及“按照各自职责”“绩效等”的分工和范围，均由外部事实或有权解释核定；部门类型不另作主体门控，“等”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.Supervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第072条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-supervision.json`](../../../data/semantic_coverage/rural-revitalization-supervision.json)。
