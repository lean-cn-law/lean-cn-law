## 《民用航空法》第一百二十四条：收货人的提货权利与义务

《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）第一百二十四条分四款规定了收货人的提货权利、承运人的到达通知义务、逾期提货费用、货物遗失或逾期未到的权利主张及与第123条的关系。

模块 `CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`，命名空间 `CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`。与既有 `CivilAviation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第124条第1款（提货权利） | 非第123条所列情形 ∧ 货物到达目的地点 ∧ 缴付应付款项 ∧ 履行运输条件 → 第1款要求成立。 | `art124_consignee_delivery_right_iff`, `art124_consignee_delivery_right_negated_iff`, `art124_consignee_delivery_right_edges` |
| 第124条第2款第一句（到达通知与及时提货） | 非另有约定 ∧ 货物到达 ∧ 承运人立即通知收货人 → 承运人通知义务成立；收货人及时提货义务单独建模。 | `art124_carrier_arrival_notice_iff`, `art124_carrier_arrival_notice_negated_iff`, `art124_carrier_arrival_notice_edges`, `art124_consignee_timely_pickup_iff`, `art124_consignee_timely_pickup_negated_iff`, `art124_consignee_timely_pickup_edges` |
| 第124条第2款第二句（逾期提货费用） | 收货人逾期提货 ∧ 向承运人支付保管费等费用 → 第2句要求成立。 | `art124_consignee_overdue_fees_iff`, `art124_consignee_overdue_fees_negated_iff`, `art124_consignee_overdue_fees_edges` |
| 第124条第3款（遗失或逾期未到的权利） | 承运人承认货物已经遗失 ∨（应当到达之日起七日后（`daysSinceDueArrival ≥ 7`）∧ 货物仍未到达）→ 收货人有权依据航空货物运输合同向承运人主张权利。 | `art124_consignee_claim_on_loss_iff`, `art124_consignee_claim_on_loss_negated_iff`, `art124_consignee_claim_on_loss_edges` |
| 第124条第4款（关系不受影响） | 托运人同收货人之间的相互关系 ∧ 从托运人或者收货人获得权利的第三人之间的关系均不受影响 → 第4款要求成立。 | `art124_relationship_preserved_iff`, `art124_relationship_preserved_negated_iff`, `art124_relationship_preserved_edges` |

**未纳入本模块。** 第123条具体情形、另有约定、立即通知、及时提货、逾期提货、保管费等费用、承认遗失、应到达日、第三人关系等具体认定，均由外部事实或有权解释核定；第3款“七日后”以精确整数天数（`Nat`）表达并检查 6/7/8 日边界。

**适用说明。** 分款及分句建模，共用同款完整引文的模型已注明。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_024/articles/第124条.md`；全国覆盖登记见 [`data/semantic_coverage/civil-aviation-consignee-delivery-rights.json`](../../../data/semantic_coverage/civil-aviation-consignee-delivery-rights.json)。
