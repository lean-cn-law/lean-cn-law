# 以没收财产偿还正当债务：刑法第60条的三项要件

[English](../../en/topics/criminal/criminal-debt-repayment-confiscated-property.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean) · [映射分片](../../mapping/criminal/criminal-debt-repayment-confiscated-property.md)

《刑法》第60条规定：没收财产以前犯罪分子所负的正当债务，需要以没收的财产偿还的，经债权人请求，应当偿还。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十条。
- 与既有总则模块不重复。
- 未纳入：“正当债务”“没收财产以前”“需要以没收的财产偿还”“债权人请求”的认定，原债务的清偿顺位，第59条没收财产范围。

## 模型核到的边界

- **第60条（以没收财产偿还正当债务）**：没收财产以前犯罪分子所负的正当债务 ∧ 需要以没收的财产偿还 ∧ 经债权人请求 → 应当以没收的财产偿还。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“正当债务”**：范围与认定标准。
2. **“需要以没收的财产偿还”**：认定标准。
3. **清偿顺位**：与第36条民事赔偿等的先后关系（不在本模型）。

## 范围与验证

- 模型证明的是第60条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
