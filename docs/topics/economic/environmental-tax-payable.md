# 应纳税额计算方法：环境保护税法第11条

[English](../../en/topics/economic/environmental-tax-payable.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean) · [映射分片](../../mapping/economic/environmental-tax-payable.md)

《环境保护税法》第11条规定四类应税污染物应纳税额的计算方法。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：污染当量数、排放量、超标分贝数及税额的数值认定。

## 模型核到的边界

- **第11条**：大气污染当量数乘以税额 ∧ 水污染当量数乘以税额 ∧ 固体废物排放量乘以税额 ∧ 噪声超标分贝数对应税额。

## 算例与边界

- 四类规则全成立时成立；任一类否定时否定；任一类未定时未定。

## 待法学复核的问题

1. **“具体适用税额”**：地方确定税额与附表幅度的适用关系。
2. **噪声“对应的具体适用税额”**：超标分贝数对应税额的适用方式。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPayable`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPayable.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
