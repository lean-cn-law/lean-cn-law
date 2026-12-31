## 《保险法》第二十九条：再保险中的禁止性规则

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十九条分三款禁止再保险接受人向原保险投保人收取保费、禁止原保险方直接向再保险接受人请求赔付，并禁止再保险分出人以接受人未履约为由拒绝或迟延履行原保险责任。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第1款（禁止向原投保人收取保费） | 不存在再保险接受人向原保险投保人要求支付保险费行为 → 第1款要求成立。 | `art29_reinsurer_premium_demand_iff`, `art29_reinsurer_premium_demand_negated_iff`, `art29_reinsurer_premium_demand_edges` |
| 第29条第2款（禁止原保险方直接请求） | 不存在原保险的被保险人或者受益人向再保险接受人提出赔付请求行为 → 第2款要求成立。 | `art29_claim_against_reinsurer_iff`, `art29_claim_against_reinsurer_negated_iff`, `art29_claim_against_reinsurer_edges` |
| 第29条第3款（禁止以未履约为由拒绝或迟延） | 不存在（再保险接受人未履行再保险责任 ∧ 再保险分出人拒绝履行或者迟延履行原保险责任）→ 第3款要求成立。 | `art29_ceding_insurer_refusal_iff`, `art29_ceding_insurer_refusal_negated_iff`, `art29_ceding_insurer_refusal_edges` |

**未纳入本模块。** 收取保费、提出请求、未履行再保险责任及拒绝或迟延履行的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模，各款为禁止性规则。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-reinsurance-prohibitions.json`](../../../data/semantic_coverage/insurance-reinsurance-prohibitions.json)。
