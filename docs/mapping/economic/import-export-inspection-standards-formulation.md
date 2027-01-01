## 《进出口商品检验法》第七条：目录商品检验依据、强制性要求制定与国外标准参照

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第七条规定列入目录商品按国家技术规范强制性要求检验；尚未制定的应依法及时制定；未制定之前可参照国家商检部门指定的国外有关标准检验。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条第一句（检验依据） | 列入目录商品按国家技术规范强制性要求检验 → 要求成立。 | `art7_inspection_basis_iff`, `art7_inspection_basis_negated_iff`, `art7_inspection_basis_edges` |
| 第7条第二句（及时制定） | 已制定 ∨ 尚未制定时依法及时制定 → 要求成立。 | `art7_timely_formulation_iff`, `art7_timely_formulation_negated_iff`, `art7_timely_formulation_edges` |
| 第7条第三句（国外标准参照） | 已制定 ∨ 未制定之前可参照指定国外标准检验 → 要求成立。 | `art7_foreign_standard_reference_iff`, `art7_foreign_standard_reference_negated_iff`, `art7_foreign_standard_reference_edges` |

**未纳入本模块。** 列入目录商品、国家技术规范强制性要求、及时制定及国外标准指定的具体认定，均由外部事实或有权解释核定；“可以参照”为授权性规范。

**适用说明。** 分句建模，共用第7条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-standards-formulation.json`](../../../data/semantic_coverage/import-export-inspection-standards-formulation.json)。
