## 《进出口商品检验法》第二条：国家商检部门与地方商检机构

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二条规定国务院设立国家商检部门主管全国进出口商品检验工作，国家商检部门设在各地的商检机构管理所辖地区进出口商品检验工作。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第一句（国家商检部门） | 国务院设立国家商检部门并主管全国工作 → 第一句要求成立。 | `art2_national_department_iff`, `art2_national_department_negated_iff`, `art2_national_department_edges` |
| 第2条第二句（地方商检机构） | 各地商检机构管理所辖地区工作 → 第二句要求成立。 | `art2_local_institutions_iff`, `art2_local_institutions_negated_iff`, `art2_local_institutions_edges` |

**未纳入本模块。** 机构设立、主管范围及所辖地区管理工作的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第2条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean --check-downstream`（生成 4 个候选：4 有效、0 无效；拦截 4/4，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-administration.json`](../../../data/semantic_coverage/import-export-inspection-administration.json)。
