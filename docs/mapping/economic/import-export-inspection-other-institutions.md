## 《进出口商品检验法》第九条：其他检验机构实施检验的衔接

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第九条规定法律、行政法规规定由其他检验机构实施检验的进出口商品或者检验项目，依照有关法律、行政法规的规定办理。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条（其他检验机构衔接） | 法律行政法规规定由其他机构检验 ∧ 依照有关规定办理 → 第9条要求成立。 | `art9_other_institutions_iff`, `art9_other_institutions_negated_iff`, `art9_other_institutions_edges` |

**未纳入本模块。** 法律行政法规依据、其他检验机构及依照办理的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第9条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-other-institutions.json`](../../../data/semantic_coverage/import-export-inspection-other-institutions.json)。
