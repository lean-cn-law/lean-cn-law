# 立法目的：环境保护税法第1条

[English](../../en/topics/economic/environmental-tax-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean) · [映射分片](../../mapping/economic/environmental-tax-purpose.md)

《环境保护税法》第1条规定本法立法目的：保护和改善环境、减少污染物排放、推进生态文明建设。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：三项立法目的实现情况的具体认定。

## 模型核到的边界

- **第1条**：保护和改善环境 ∧ 减少污染物排放 ∧ 推进生态文明建设。

## 算例与边界

- 三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **立法目的条款的可裁判性**：第1条能否单独作为解释或裁判依据。
2. **“生态文明建设”**：其判断标准是否与生态环境保护目标相衔接。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPurpose.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
