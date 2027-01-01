## 《黑土地保护法》第三十条：非法占用或损毁农田基础设施的处罚

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第三十条：非法占用或者损毁黑土地农田基础设施的，由县级以上地方人民政府农业农村、水行政等部门责令停止违法行为，限期恢复原状，处恢复费用一倍以上三倍以下罚款。

模块 `CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`，命名空间 `CnLaw.Semantics.BlackSoil.FarmlandInfrastructurePenalty`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条 | 非法占用或损毁黑土地农田基础设施时，须责令停止违法行为 ∧ 限期恢复原状 ∧ 罚款金额在恢复费用 1 倍以上 3 倍以下（精确 Nat）→ 第30条要求成立；条件不成立视为未触发。 | `art30_iff`, `art30_negated_iff`, `art30_edges` |

**未纳入本模块。** 非法占用或损毁、责令、恢复原状及恢复费用的具体认定，由外部事实或有权解释核定；罚款范围按精确 Nat `恢复费用 ≤ 罚款 ≤ 3 × 恢复费用` 刻画，1 倍与 3 倍边界均含。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean --check-downstream`（生成 19 个候选：19 有效、0 无效；拦截 19/19，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-farmland-infrastructure-penalty.json`](../../../data/semantic_coverage/black-soil-farmland-infrastructure-penalty.json)。
