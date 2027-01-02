## 《进出口商品检验法》第二十八条：对复验结论或处罚决定不服的救济

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二十八条规定当事人对复验结论或处罚决定不服的，可以依法申请行政复议，也可以依法向人民法院提起诉讼。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条（救济途径） | 未不服 ∨ 可以依法申请行政复议或提起诉讼 → 第28条要求成立。 | `art28_remedies_against_decisions_iff`, `art28_remedies_against_decisions_negated_iff`, `art28_remedies_against_decisions_edges` |

**未纳入本模块。** 复验结论、处罚决定不服及行政复议或诉讼的具体认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第28条为条件式。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-remedies-decisions.json`](../../../data/semantic_coverage/import-export-inspection-remedies-decisions.json)。
