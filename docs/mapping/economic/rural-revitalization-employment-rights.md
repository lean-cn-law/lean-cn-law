## 《乡村振兴促进法》第五十七条：鼓励进城务工与平等就业保障

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第五十七条：各级人民政府及其有关部门应当采取措施鼓励农民进城务工，全面落实城乡劳动者平等就业、同工同酬，依法保障农民工工资支付和社会保障权益。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第57条 | 鼓励农民进城务工 ∧ 全面落实城乡劳动者平等就业、同工同酬 ∧ 依法保障农民工工资支付 ∧ 依法保障农民工社会保障权益 全部成立 → 第57条要求成立。 | `art57_iff`, `art57_negated_iff`, `art57_edges` |

**未纳入本模块。** 四项要求是否履行及“平等就业、同工同酬”“依法保障”的认定，均由外部事实或有权解释核定；“各级人民政府及其有关部门”为责任主体，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/EmploymentRights.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第057条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-employment-rights.json`](../../../data/semantic_coverage/rural-revitalization-employment-rights.json)。
