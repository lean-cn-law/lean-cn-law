## 《进出口商品检验法》第十四条：重要进口商品和大型成套设备装运前预检验、监造监装

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第十四条规定对重要进口商品和大型成套设备，收货人依合同约定在出口国装运前预检验、监造或监装，主管部门加强监督；商检机构根据需要可以派检验人员参加。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条（装运前检验监督） | 重要商品成套设备 ∧ 依合同约定预检验监造监装 ∧ 主管部门监督 ∧ 商检机构可派员参加 → 第14条要求成立。 | `art14_preshipment_inspection_supervision_iff`, `art14_preshipment_inspection_supervision_negated_iff`, `art14_preshipment_inspection_supervision_edges` |

**未纳入本模块。** 重要商品成套设备范围、合同约定的装运前检验监造监装、主管部门监督及商检机构派员的具体认定，均由外部事实或有权解释核定；“可以派出”为授权性规范。

**适用说明。** 第14条为四项合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-preshipment-supervision.json`](../../../data/semantic_coverage/import-export-inspection-preshipment-supervision.json)。
