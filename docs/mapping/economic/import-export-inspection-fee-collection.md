## 《进出口商品检验法》第三十七条：检验和检验鉴定业务的收费

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第三十七条规定商检机构和其他检验机构依照本法规定实施检验和办理检验鉴定业务，依照国家有关规定收取费用。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条（检验鉴定收费） | 依本法实施检验办理鉴定业务 ∧ 依照国家有关规定收费 → 第37条要求成立。 | `art37_fee_collection_iff`, `art37_fee_collection_negated_iff`, `art37_fee_collection_edges` |

**未纳入本模块。** 实施检验鉴定业务及收费规定的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第37条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-fee-collection.json`](../../../data/semantic_coverage/import-export-inspection-fee-collection.json)。
