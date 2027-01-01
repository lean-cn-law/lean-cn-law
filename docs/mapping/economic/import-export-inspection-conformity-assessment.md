## 《进出口商品检验法》第六条：合格评定活动、合格评定程序与检验结果采信

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第六条规定必须实施的检验是确定列入目录商品是否符合国家技术规范强制性要求的合格评定活动；列举合格评定程序；商检机构可以采信检验机构检验结果，国家商检部门对检验机构实行目录管理。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第1款（合格评定定义） | 检验属于确定列入目录商品符合国家技术规范强制性要求的合格评定活动 → 第1款要求成立。 | `art6_mandatory_inspection_definition_iff`, `art6_mandatory_inspection_definition_negated_iff`, `art6_mandatory_inspection_definition_edges` |
| 第6条第2款（合格评定程序） | 程序包括所列各项及组合 → 第2款要求成立。 | `art6_procedures_iff`, `art6_procedures_negated_iff`, `art6_procedures_edges` |
| 第6条第3款第一句（采信检验结果） | 商检机构可以采信检验机构检验结果 → 要求成立。 | `art6_results_adoption_iff`, `art6_results_adoption_negated_iff`, `art6_results_adoption_edges` |
| 第6条第3款第二句（检验机构目录管理） | 国家商检部门对检验机构实行目录管理 → 要求成立。 | `art6_institutions_catalogue_iff`, `art6_institutions_catalogue_negated_iff`, `art6_institutions_catalogue_edges` |

**未纳入本模块。** 列入目录商品、技术规范、合格评定程序各项及采信、目录管理的具体认定，均由外部事实或有权解释核定；“可以采信”为授权性规范。

**适用说明。** 分款及分句建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-conformity-assessment.json`](../../../data/semantic_coverage/import-export-inspection-conformity-assessment.json)。
