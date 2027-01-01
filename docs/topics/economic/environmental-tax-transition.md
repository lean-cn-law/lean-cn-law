# 征收环境保护税与停止征收排污费：环境保护税法第28条

[English](../../en/topics/economic/environmental-tax-transition.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean) · [映射分片](../../mapping/economic/environmental-tax-transition.md)

《环境保护税法》第28条规定自本法施行之日起依照本法征收环境保护税，不再征收排污费。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：施行日期、征收及停征事实的具体认定。

## 模型核到的边界

- **第28条**：自本法施行之日起依照本法规定征收环境保护税 ∧ 不再征收排污费。

## 算例与边界

- 两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **“不再征收排污费”**：此前欠缴排污费的追缴及跨期衔接。
2. **排污费与环境保护税的费改税衔接**：缴纳责任及退费处理。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTransition.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
