# 税目税额与地方适用税额的确定：环境保护税法第6条

[English](../../en/topics/economic/environmental-tax-rates.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean) · [映射分片](../../mapping/economic/environmental-tax-rates.md)

《环境保护税法》第6条分两款规定税目税额依照所附税目税额表执行，以及地方大气、水污染物具体适用税额的确定调整程序。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：税额幅度、考量因素与备案程序的具体认定。

## 模型核到的边界

- **第6条第1款**：税目 ∧ 税额依照所附《环境保护税税目税额表》执行。
- **第6条第2款**：省级政府提出 ∧ 考虑环境承载能力 ∧ 考虑污染物排放现状 ∧ 考虑经济社会生态发展目标要求 ∧ 在税额幅度内 ∧ 报同级人大常委会决定 ∧ 报全国人大常委会和国务院备案。

## 算例与边界

- 第1款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款七项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第2款“统筹考虑”三项因素**：是否均必须实际考量及考量权重。
2. **第2款“报同级人民代表大会常务委员会决定”**：省级人大常委会能否否决或修改省级政府提出的税额。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxRates`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxRates.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
