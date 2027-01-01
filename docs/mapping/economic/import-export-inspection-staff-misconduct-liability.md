## 《进出口商品检验法》第三十六条：工作人员违法失职的行政处分与刑事责任

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第三十六条规定工作人员滥用职权故意刁难、徇私舞弊伪造检验结果或玩忽职守延误检验出证的，依法给予行政处分；构成犯罪依法追究刑事责任。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条（三类违法失职行为） | 滥用职权故意刁难、徇私舞弊伪造检验结果、玩忽职守延误检验出证任一成立 → 行为成立。 | `art36_misconduct_iff`, `art36_misconduct_negated_iff`, `art36_misconduct_edges` |
| 第36条（行政处分） | 无违法行为 ∨ 依法给予行政处分 → 行政处分要求成立。 | `art36_administrative_sanction_iff`, `art36_administrative_sanction_negated_iff`, `art36_administrative_sanction_edges` |
| 第36条（刑事责任） | 未构成犯罪 ∨ 构成犯罪时依法追究刑事责任 → 刑事责任要求成立。 | `art36_criminal_liability_iff`, `art36_criminal_liability_negated_iff`, `art36_criminal_liability_edges` |

**未纳入本模块。** 三类行为、行政处分及犯罪构成的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第36条分行为、行政处分、刑事责任建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-staff-misconduct-liability.json`](../../../data/semantic_coverage/import-export-inspection-staff-misconduct-liability.json)。
