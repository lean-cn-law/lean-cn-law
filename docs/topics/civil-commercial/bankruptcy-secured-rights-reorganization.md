# 重整期间担保权暂停行使与借款担保：企业破产法第75条

[English](../../en/topics/civil-commercial/bankruptcy-secured-rights-reorganization.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/SecuredRightsInReorganization.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-secured-rights-reorganization.md)

《企业破产法》第75条规定：在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。

## 法源与范围

- 《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）。
- 与既有 `Bankruptcy` 模块不重复。
- 未纳入：重整期间、担保权暂停、担保物风险、恢复行使请求及继续营业借款担保的具体认定。

## 模型核到的边界

- **第75条第1款前句**：重整期间 ∧ 担保权暂停行使。
- **第75条第1款但书**：重整期间 ∧ 担保物损坏或价值明显减少可能足以危害权利 ∧ 向法院请求恢复行使担保权。
- **第75条第2款**：重整期间 ∧ 债务人或管理人为继续营业借款 ∧ 可为该借款设定担保。

## 算例与边界

- 三部分分别建模，均为合取要件；“可以为该借款设定担保”作为裁量措施入参。

## 待法学复核的问题

1. **“价值明显减少的可能”**：风险评估标准。
2. **“为该借款设定担保”**：担保优先顺位。

## 范围与验证

- 模型证明的是第75条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Bankruptcy/SecuredRightsInReorganization.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
