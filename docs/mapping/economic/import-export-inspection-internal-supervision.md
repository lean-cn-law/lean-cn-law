## 《进出口商品检验法》第三十条：内部监督制度与主要岗位职责分离制约

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第三十条规定建立健全内部监督制度并对工作人员执法活动监督检查，以及受理报检、检验、出证放行等主要岗位职责明确、相互分离相互制约。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条第1款（内部监督） | 建立健全内部监督制度 ∧ 对执法活动监督检查 → 第1款要求成立。 | `art30_internal_supervision_iff`, `art30_internal_supervision_negated_iff`, `art30_internal_supervision_edges` |
| 第30条第2款（岗位分离制约） | 主要岗位职责权限明确 ∧ 相互分离相互制约 → 第2款要求成立。 | `art30_post_separation_iff`, `art30_post_separation_negated_iff`, `art30_post_separation_edges` |

**未纳入本模块。** 内部监督制度、执法活动监督检查及主要岗位职责权限的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-internal-supervision.json`](../../../data/semantic_coverage/import-export-inspection-internal-supervision.json)。
