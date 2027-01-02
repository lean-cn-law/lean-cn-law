## 《进出口商品检验法》第二十三条：认证认可监督管理部门实施认证管理

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二十三条规定国务院认证认可监督管理部门根据国家统一的认证制度，对有关进出口商品实施认证管理。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条（认证管理） | 国务院认证认可监督管理部门根据国家统一认证制度实施认证管理 → 第23条要求成立。 | `art23_certification_management_iff`, `art23_certification_management_negated_iff`, `art23_certification_management_edges` |

**未纳入本模块。** 监督管理部门、国家统一认证制度及认证管理的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第23条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-certification-management.json`](../../../data/semantic_coverage/import-export-inspection-certification-management.json)。
