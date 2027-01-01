# 核定计算情形下的税务机关核定：环境保护税法第21条

[English](../../en/topics/economic/environmental-tax-verification.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean) · [映射分片](../../mapping/economic/environmental-tax-verification.md)

《环境保护税法》第21条规定依照第10条第4项核定计算污染物排放量的，由税务机关会同生态环境主管部门核定种类、数量和应纳税额。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：第10条第4项适用情形与核定结论的具体认定。

## 模型核到的边界

- **第21条**：依照第10条第4项核定计算污染物排放量的，税务机关会同生态环境主管部门核定污染物排放种类 ∧ 数量 ∧ 应纳税额。

## 算例与边界

- 条件不成立时视为未触发而成立；条件成立且三项核定后果全部成立时成立；条件成立而任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“会同”**：税务机关与生态环境主管部门的主从关系及分歧处理。
2. **“核定计算”与纳税人自行申报的衔接**：核定后纳税人能否另行申报或申请复核。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
