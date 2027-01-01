# 计税依据：环境保护税法第7条

[English](../../en/topics/economic/environmental-tax-tax-basis.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean) · [映射分片](../../mapping/economic/environmental-tax-tax-basis.md)

《环境保护税法》第7条规定四类应税污染物计税依据的确定方法。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：排放量、污染当量数与超标分贝数的具体计算。

## 模型核到的边界

- **第7条**：大气污染物按污染当量数 ∧ 水污染物按污染当量数 ∧ 固体废物按排放量 ∧ 噪声按超标分贝数确定计税依据。

## 算例与边界

- 四类方法全成立时成立；任一类否定时否定；任一类未定时未定。

## 待法学复核的问题

1. **污染当量数的折算**：排污量与当量值的折算规则及与第8条的关系。
2. **噪声“超过国家规定标准”**：所指标准及超标分贝数的测量规范。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTaxBasis`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxTaxBasis.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
