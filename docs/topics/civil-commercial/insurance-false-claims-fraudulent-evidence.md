# 虚假报案、故意制造事故与伪造证据：保险法第27条

[English](../../en/topics/civil-commercial/insurance-false-claims-fraudulent-evidence.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean) · [映射分片](../../mapping/civil-commercial/insurance-false-claims-fraudulent-evidence.md)

《保险法》第27条规定虚假报案、故意制造保险事故、使用伪造变造证据的后果，以及有前三款行为之一致保险人支付或支出的返还或赔偿义务。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分四款及分句建模，第2款两个模型共用该款完整引文。
- 未纳入：各项事实与法律概念的具体认定；第43条具体内容不在本模型。

## 模型核到的边界

- **第27条第1款**：未发生保险事故 ∧ 谎称发生 ∧ 提出赔付请求 → 解除合同且不退保费。
- **第27条第2款**：故意制造事故 → 解除合同且不赔；但书：非第43条情形不退还保险费。
- **第27条第3款**：事故发生后 ∧ 使用伪造变造证据 ∧ 编造原因或夸大损失 → 对虚报部分不赔。
- **第27条第4款**：有前三款行为之一 ∧ 致保险人支付或支出 → 退回或赔偿。

## 算例与边界

- 合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。
- 第2款但书：属于第43条情形时否定。

## 待法学复核的问题

1. **“谎称”与“故意制造”**：主观要件的证明。
2. **“虚报的部分”**：损失范围的划分。
3. **第43条**：故意制造事故中退还保费的例外。

## 范围与验证

- 模型证明的是第27条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
