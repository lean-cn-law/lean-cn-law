# 专项资金与乡村振兴基金：乡村振兴促进法第62条

[English](../../en/topics/economic/rural-revitalization-finance-support.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean) · [映射分片](../../mapping/economic/rural-revitalization-finance-support.md)

《乡村振兴促进法》第62条分三款规定专项资金按规定支持乡村振兴、市场化乡村振兴基金及地方优化投融资环境。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项要求履行情况与“按照规定”“市场化方式”等概念解释。

## 模型核到的边界

- **第62条第1款**：按规定管理使用专项资金、基金 ∧ 加强对乡村振兴的支持。
- **第62条第2款**：支持以市场化方式设立乡村振兴基金 ∧ 重点支持乡村产业发展和公共基础设施建设。
- **第62条第3款**：优化乡村营商环境 ∧ 鼓励创新投融资方式 ∧ 引导社会资本投向乡村。

## 算例与边界

- 第1款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第3款三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“按照规定”**：所指规定范围及“相关专项资金、基金”的识别。
2. **第2款“市场化方式”**：是否排除财政直接出资设立。
3. **第3款“引导社会资本”**：是否包括间接引导政策工具。

## 范围与验证

- 模型证明的是第62条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
