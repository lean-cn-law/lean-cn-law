## 《船舶吨税法》第二十条：吨税征收的补充适用

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第二十条：吨税的征收，本法未作规定的，依照有关税收征收管理的法律、行政法规的规定执行。

模块 `CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条（补充适用） | 吨税征收 ∧ 本法未作规定 ∧ 依照税收征收管理法律行政法规执行 → 第20条要求成立。 | `art20_tax_collection_fallback_iff`, `art20_tax_collection_fallback_negated_iff`, `art20_tax_collection_fallback_edges` |

**未纳入本模块。** 征收事项、本法无规定与补充适用的具体认定，均由外部规范或事实核定。

**适用说明。** 第20条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-collection-fallback.json`](../../../data/semantic_coverage/tonnage-tax-collection-fallback.json)。
