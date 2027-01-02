## 《环境保护税法》第二十四条：鼓励环保投入与自动监测设备支持

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）第二十四条：各级人民政府应当鼓励纳税人加大环境保护建设投入，对纳税人用于污染物自动监测设备的投资予以资金和政策支持。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条 | 鼓励纳税人加大环保建设投入 ∧ 对自动监测设备投资予以资金支持 ∧ 对同一投资予以政策支持 三项全部成立 → 第24条要求成立。 | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**未纳入本模块。** 鼓励、建设投入及资金和政策支持的认定，由外部事实或有权解释核定；各级人民政府为责任主体，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxSupport.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-support.json`](../../../data/semantic_coverage/environmental-tax-support.json)。
