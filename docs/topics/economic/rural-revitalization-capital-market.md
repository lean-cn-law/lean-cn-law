# 多层次资本市场与农产品期货：乡村振兴促进法第64条

[English](../../en/topics/economic/rural-revitalization-capital-market.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean) · [映射分片](../../mapping/economic/rural-revitalization-capital-market.md)

《乡村振兴促进法》第64条规定国家健全多层次资本市场、推动涉农企业融资及发挥农产品期货功能。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况与“多层次资本市场”“多种方式”等概念解释。

## 模型核到的边界

- **第64条**：健全多层次资本市场 ∧ 多渠道推动涉农企业股权融资 ∧ 发展并规范债券市场 ∧ 促进涉农企业利用多种方式融资 ∧ 丰富农产品期货品种 ∧ 发挥期货市场价格发现和风险分散功能。

## 算例与边界

- 六项任务全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“发展并规范债券市场”**：发展与规范是否应拆分为独立义务。
2. **“发挥期货市场价格发现和风险分散功能”**：作为监管目标还是可判断的法定义务。

## 范围与验证

- 模型证明的是第64条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.CapitalMarket`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CapitalMarket.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
