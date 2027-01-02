# 收货人的提货权利与义务：民用航空法第124条

[English](../../en/topics/economic/civil-aviation-consignee-delivery-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean) · [映射分片](../../mapping/economic/civil-aviation-consignee-delivery-rights.md)

《民用航空法》第124条规定收货人的提货权利、到达通知与及时提货、逾期提货费用、遗失或应到达之日起七日后仍未到达的权利主张，以及不影响托运人与收货人及第三人之间关系。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分四款及分句建模，共用同款完整引文的模型已注明。
- 未纳入：各项事实与法律概念的具体认定；第3款“七日后”以精确整数天数表达。

## 模型核到的边界

- **第124条第1款**：非第123条所列情形 ∧ 货物到达目的地点 ∧ 缴付应付款项 ∧ 履行运输条件。
- **第124条第2款第一句**：非另有约定 ∧ 货物到达 ∧ 立即通知；收货人及时提货单独建模。
- **第124条第2款第二句**：逾期提货 ∧ 支付保管费等费用。
- **第124条第3款**：承认遗失 ∨（应到达日起届满 7 日 ∧ 仍未到达）。
- **第124条第4款**：托运人与收货人关系及第三人关系均不受影响。

## 算例与边界

- 合取模型：全部要件成立时成立；任一否定时否定。
- 第3款：已过 6 日不满足，7 日、8 日满足；承认遗失单独满足；未承认且无 7 日或已到达则否定；未定时未定。

## 待法学复核的问题

1. **“应当到达之日起七日后”**：起算点与期间性质（自然日或工作日）。
2. **“另有约定”**：对通知义务的变更范围。
3. **“第三人之间的关系”**：第三人的范围及权利继受。

## 范围与验证

- 模型证明的是第124条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
