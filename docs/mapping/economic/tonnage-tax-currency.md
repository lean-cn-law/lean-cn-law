## 《船舶吨税法》第十九条：吨税税款、滞纳金、罚款以人民币计算

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第十九条：吨税税款、税款滞纳金、罚款以人民币计算。

模块 `CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条（计价币种） | 吨税税款以人民币计算 ∧ 税款滞纳金以人民币计算 ∧ 罚款以人民币计算 → 第19条要求成立。 | `art19_currency_denomination_iff`, `art19_currency_denomination_negated_iff`, `art19_currency_denomination_edges` |

**未纳入本模块。** 税款、滞纳金与罚款的金额与计价币种的具体认定，均由外部规范或事实核定。

**适用说明。** 第19条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-currency.json`](../../../data/semantic_coverage/tonnage-tax-currency.json)。
