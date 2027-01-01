## 《进出口商品检验法》第二十条：列入目录出口商品的出厂前质量监督管理和检验

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二十条规定商检机构根据便利对外贸易的需要，可以按照国家规定对列入目录的出口商品进行出厂前的质量监督管理和检验。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条（出厂前质量监管） | 不属列入目录出口商品 ∨ 商检机构按国家规定可进行出厂前质量监管检验 → 第20条要求成立。 | `art20_pre_release_quality_inspection_iff`, `art20_pre_release_quality_inspection_negated_iff`, `art20_pre_release_quality_inspection_edges` |

**未纳入本模块。** 列入目录出口商品、便利对外贸易需要及出厂前质量监督管理检验的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第20条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-pre-release-quality.json`](../../../data/semantic_coverage/import-export-inspection-pre-release-quality.json)。
