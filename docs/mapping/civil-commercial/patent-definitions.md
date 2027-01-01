## 《专利法》第二条：发明创造、发明、实用新型与外观设计定义

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第二条规定发明创造是指发明、实用新型和外观设计，并分别界定发明、实用新型和外观设计。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`。与既有 `Patent*` 各模块不重复。按条文四段分别建模。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（范围） | 发明属于发明创造 ∧ 实用新型属于发明创造 ∧ 外观设计属于发明创造 → 发明创造范围要求成立。 | `art2_scope_iff`, `art2_scope_negated_iff`, `art2_scope_edges` |
| 第2条（发明） | 针对产品、方法或其改进 ∧ 提出新的技术方案 → 发明定义要求成立。 | `art2_invention_iff`, `art2_invention_negated_iff`, `art2_invention_edges` |
| 第2条（实用新型） | 针对产品形状、构造或其结合 ∧ 提出适于实用的新技术方案 → 实用新型定义要求成立。 | `art2_utility_model_iff`, `art2_utility_model_negated_iff`, `art2_utility_model_edges` |
| 第2条（外观设计） | 针对产品整体或局部形状图案等 ∧ 富有美感 ∧ 适于工业应用的新设计 → 外观设计定义要求成立。 | `art2_design_iff`, `art2_design_negated_iff`, `art2_design_edges` |

**未纳入本模块。** 具体“新的技术方案”“适于实用”“富有美感并适于工业应用”的判断，由外部事实或有权解释核定；本模块不对具体申请客体作可专利性结论。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDefinitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentDefinitions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-definitions.json`](../../../data/semantic_coverage/patent-definitions.json)。
