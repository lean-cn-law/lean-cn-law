## 《进出口商品检验法》第一条：立法目的

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第一条规定立法目的：加强进出口商品检验工作、规范检验行为、维护社会公共利益和进出口贸易有关各方合法权益、促进对外经济贸易关系顺利发展。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.Purpose`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.Purpose`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（四项目的） | 加强检验工作 ∧ 规范检验行为 ∧ 维护公共利益与各方权益 ∧ 促进对外经贸关系发展 → 第1条目的要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 四项目的的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为四项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean --check-downstream`（生成 13 个候选：13 有效、0 无效；拦截 13/13，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-purpose.json`](../../../data/semantic_coverage/import-export-inspection-purpose.json)。
