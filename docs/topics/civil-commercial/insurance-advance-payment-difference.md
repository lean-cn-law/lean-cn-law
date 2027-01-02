# 先予支付与差额支付：保险法第25条

[English](../../en/topics/civil-commercial/insurance-advance-payment-difference.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean) · [映射分片](../../mapping/civil-commercial/insurance-advance-payment-difference.md)

《保险法》第25条规定保险人在收到请求和有关证明资料之日起六十日内数额不能确定时的先予支付，以及最终确定数额后支付相应差额。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分句建模，共用第25条完整引文。
- 未纳入：各项事实与法律概念的具体认定；六十日以精确整数天数表达。

## 模型核到的边界

- **第25条前句**：六十日内（`daysSinceRequestAndMaterials ≤ 60`）∧ 数额不能确定 ∧ 先予支付可以确定数额。
- **第25条后句**：最终确定数额 ∧ 支付相应差额。

## 算例与边界

- 六十日：第60日成立、第61日否定；数额不能确定或先予支付否定时否定；其余要件成立而部分未定时未定。
- 后句两要件全部成立时成立；任一否定时否定。

## 待法学复核的问题

1. **“六十日内”**：起算日与期间计算。
2. **“可以确定的数额”**：已有证明资料的证明力判断。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.AdvancePaymentAndDifference`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/AdvancePaymentAndDifference.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
