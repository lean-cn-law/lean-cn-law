# 再保险中的禁止性规则：保险法第29条

[English](../../en/topics/civil-commercial/insurance-reinsurance-prohibitions.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean) · [映射分片](../../mapping/civil-commercial/insurance-reinsurance-prohibitions.md)

《保险法》第29条分三款禁止再保险接受人向原保险投保人要求保费、禁止原保险被保险人或者受益人向再保险接受人请求赔付，并禁止再保险分出人以接受人未履约为由拒绝或迟延履行原保险责任。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：各项行为与法律概念的具体认定。

## 模型核到的边界

- **第29条第1款**：不存在向原保险投保人要求支付保险费行为。
- **第29条第2款**：不存在原保险被保险人或者受益人向再保险接受人提出赔付请求行为。
- **第29条第3款**：不存在（接受人未履行再保险责任 ∧ 分出人拒绝或迟延履行原保险责任）。

## 算例与边界

- 第1、2款：行为不存在时成立；存在时否定；未定时未定。
- 第3款：任一要件否定时成立；两者同时成立时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“未履行再保险责任”**：判断标准及抗辩。
2. **“拒绝履行或者迟延履行”**：行为形态与举证。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
