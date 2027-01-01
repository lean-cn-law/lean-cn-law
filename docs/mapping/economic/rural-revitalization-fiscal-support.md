## 《乡村振兴促进法》第五十八条：农业支持保护体系与财政投入保障

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第五十八条分三款：第1款规定国家建立健全农业支持保护体系和实施乡村振兴战略财政投入保障制度，县级以上人民政府优先保障财政投入并确保持续增长和相适应；第2款规定省级人民政府可以依法发行政府债券用于现代农业设施和乡村建设；第3款规定各级人民政府完善涉农资金统筹整合长效机制、强化财政资金监督管理、全面实施预算绩效管理并提高资金使用效益。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第58条第1款 | 六项农业支持保护与财政投入任务全部成立 → 第1款要求成立。 | `art58_paragraph1_iff`, `art58_paragraph1_negated_iff`, `art58_paragraph1_edges` |
| 第58条第2款 | 省级人民政府依法发行政府债券 ∧ 债券用于现代农业设施和乡村建设 → 第2款授权要求成立。 | `art58_paragraph2_iff`, `art58_paragraph2_negated_iff`, `art58_paragraph2_edges` |
| 第58条第3款 | 四项资金管理与绩效任务全部成立 → 第3款要求成立。 | `art58_paragraph3_iff`, `art58_paragraph3_negated_iff`, `art58_paragraph3_edges` |

**未纳入本模块。** 各项任务是否履行、“依法”“现代农业设施建设和乡村建设”“预算绩效管理”等内容的认定，均由外部事实或有权解释核定；第2款为授权性规范（“可以”），非强制发行义务。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第058条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-fiscal-support.json`](../../../data/semantic_coverage/rural-revitalization-fiscal-support.json)。
