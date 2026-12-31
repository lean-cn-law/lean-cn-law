## 《保险法》第二十五条：先予支付与差额支付

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十五条规定六十日内数额不能确定时的先予支付，以及最终确定数额后支付相应差额。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条前句（先予支付） | 自收到请求和有关证明资料之日起六十日内（`daysSinceRequestAndMaterials ≤ 60`）∧ 数额不能确定 ∧ 先予支付可以确定数额 → 前句要求成立。 | `art25_advance_payment_iff`, `art25_advance_payment_negated_iff`, `art25_advance_payment_edges` |
| 第25条后句（差额支付） | 最终确定数额 ∧ 支付相应差额 → 后句要求成立。 | `art25_final_difference_iff`, `art25_final_difference_negated_iff`, `art25_final_difference_edges` |

**未纳入本模块。** 收到请求资料之日、数额确定、先予支付、最终确定与差额支付的认定，均由外部事实或有权解释核定；六十日期限以精确整数天数表达并检查 60/61 日边界。

**适用说明。** 分句建模，共用第25条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-advance-payment-difference.json`](../../../data/semantic_coverage/insurance-advance-payment-difference.json)。
