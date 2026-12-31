## 《刑法》第六十条：以没收财产偿还正当债务

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十条：没收财产以前犯罪分子所负的正当债务，需要以没收的财产偿还的，经债权人请求，应当偿还。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime` · 命名空间 `CnLaw.Semantics.CriminalDebtRepaymentConfiscatedProperty`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第60条（以没收财产偿还正当债务） | 没收财产以前犯罪分子所负的正当债务 ∧ 需要以没收的财产偿还 ∧ 经债权人请求 → 应当以没收的财产偿还。 | `art60_debt_repayment_iff`, `art60_debt_repayment_negated_iff`, `art60_debt_repayment_edges` |

**未纳入本模块。** “正当债务”“没收财产以前”“需要以没收的财产偿还”“债权人请求”的认定，原债务的清偿顺位，第59条没收财产范围，均由外部规范或事实核定。

**适用说明。** 第60条“应当以没收的财产偿还”为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第060条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-debt-repayment-confiscated-property.json`](../../../data/semantic_coverage/criminal-debt-repayment-confiscated-property.json)。
