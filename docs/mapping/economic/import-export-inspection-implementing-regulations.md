## 《进出口商品检验法》第三十八条：国务院制定实施条例

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第三十八条：国务院根据本法制定实施条例。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第38条（实施条例制定） | 国务院根据本法制定实施条例 → 第38条要求成立。 | `art38_implementing_regulations_iff`, `art38_implementing_regulations_negated_iff`, `art38_implementing_regulations_edges` |

**未纳入本模块。** 国务院制定实施条例的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第38条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ImplementingRegulations.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第038条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-implementing-regulations.json`](../../../data/semantic_coverage/import-export-inspection-implementing-regulations.json)。
