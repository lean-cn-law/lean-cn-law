# 污染当量数计算与当量值附表：环境保护税法第8条

[English](../../en/topics/economic/environmental-tax-equivalent-value.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean) · [映射分片](../../mapping/economic/environmental-tax-equivalent-value.md)

《环境保护税法》第8条规定污染当量数按排放量除以当量值计算，且具体当量值依照所附《应税污染物和当量值表》执行。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：排放量、当量值及具体计算结果认定。

## 模型核到的边界

- **第8条**：大气污染物污染当量数按排放量除以当量值计算 ∧ 水污染物污染当量数按排放量除以当量值计算 ∧ 具体当量值依照《应税污染物和当量值表》执行。

## 算例与边界

- 三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **除法结果取整规则**：污染当量数是否保留小数及舍入规则。
2. **附表条目**：附表未列明的污染物是否不属于应税污染物。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxEquivalentValue`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxEquivalentValue.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
