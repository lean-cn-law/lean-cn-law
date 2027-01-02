## 《进出口商品检验法》第二十四条：认证机构按协议或受托质量认证与质量认证标志

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二十四条规定认证机构可按国务院认证认可监督管理部门同外国有关机构签订的协议或接受外国有关机构委托进行质量认证，准许在认证合格商品上使用质量认证标志。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（质量认证与标志） | 按协议或受托开展质量认证 ∧ 准许在认证合格商品上使用标志 → 第24条要求成立。 | `art24_certification_mark_and_agreements_iff`, `art24_certification_mark_and_agreements_negated_iff`, `art24_certification_mark_and_agreements_edges` |

**未纳入本模块。** 协议、外国机构委托、认证机构及质量认证标志的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第24条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-certification-mark.json`](../../../data/semantic_coverage/import-export-inspection-certification-mark.json)。
