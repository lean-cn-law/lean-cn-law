## 《船舶吨税法》第二条：吨税税目、税率依照附表执行

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第二条：吨税的税目、税率依照本法所附的《吨税税目税率表》执行。

模块 `CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（税目税率表） | 吨税的税目 ∧ 税率 ∧ 依照本法所附《吨税税目税率表》执行 → 第2条要求成立。 | `art2_tax_table_application_iff`, `art2_tax_table_application_negated_iff`, `art2_tax_table_application_edges` |

**未纳入本模块。** 税目税率表内容与适用的具体认定，均由外部规范或事实核定。

**适用说明。** 第2条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-table-application.json`](../../../data/semantic_coverage/tonnage-tax-table-application.json)。
