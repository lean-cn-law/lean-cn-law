## 《乡村振兴促进法》第六十条：新型农业补贴政策体系

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十条：国家按照增加总量、优化存量、提高效能的原则，构建以高质量绿色发展为导向的新型农业补贴政策体系。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第60条 | 增加总量 ∧ 优化存量 ∧ 提高效能 三项原则 ∧ 构建高质量绿色发展导向的新型农业补贴政策体系 → 第60条要求成立。 | `art60_iff`, `art60_negated_iff`, `art60_edges` |

**未纳入本模块。** 三项原则及“高质量绿色发展”“新型农业补贴政策体系”的具体认定，均由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第060条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-agricultural-subsidies.json`](../../../data/semantic_coverage/rural-revitalization-agricultural-subsidies.json)。
