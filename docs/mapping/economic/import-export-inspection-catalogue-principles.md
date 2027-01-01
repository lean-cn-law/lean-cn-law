## 《进出口商品检验法》第四条：检验原则与必须实施检验的商品目录

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第四条规定进出口商品检验依据五项原则（保护人类健康和安全、保护动物或者植物的生命和健康、保护环境、防止欺诈行为、维护国家安全），由国家商检部门制定、调整必须实施检验的进出口商品目录并公布实施。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（原则与目录） | 五项原则均成立 ∧ 国家商检部门制定调整目录并公布实施 → 第4条要求成立。 | `art4_catalogue_principles_iff`, `art4_catalogue_principles_negated_iff`, `art4_catalogue_principles_edges` |

**未纳入本模块。** 五项原则的具体内容及目录制定、调整、公布实施的认定，均由外部事实或有权解释核定。

**适用说明。** 第4条为五项原则与目录职责的六项合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-catalogue-principles.json`](../../../data/semantic_coverage/import-export-inspection-catalogue-principles.json)。
