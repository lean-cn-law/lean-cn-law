## 《黑土地保护法》第一条：立法目的

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第一条：为了保护黑土地资源，稳步恢复提升黑土地基础地力，促进资源可持续利用，维护生态平衡，保障国家粮食安全，制定本法。

模块 `CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`，命名空间 `CnLaw.Semantics.BlackSoil.LegislativePurpose`。与既有 `Protection`、`PlanningMonitoring`、`Trade`、`Inspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 保护黑土地资源 ∧ 恢复提升基础地力 ∧ 可持续利用 ∧ 维护生态平衡 ∧ 保障国家粮食安全 五项全部成立 → 第1条立法目的要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |

**未纳入本模块。** 五项立法目的实现情况的认定，均由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-legislative-purpose.json`](../../../data/semantic_coverage/black-soil-legislative-purpose.json)。
