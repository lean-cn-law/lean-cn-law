# 按污染当量数排序征收及项目数调整：环境保护税法第9条

[English](../../en/topics/economic/environmental-tax-pollutant-selection.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean) · [映射分片](../../mapping/economic/environmental-tax-pollutant-selection.md)

《环境保护税法》第9条分三款规定大气污染物前三项征税、水污染物分类前五项/前三项征税，以及省级增加项目数的条件与程序。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：排序、当量数、可征项数及决定、备案事实的具体认定。

## 模型核到的边界

- **第9条第1款**：排序 ∧ 征税项数 = min 3 可征项数。
- **第9条第2款**：排序 ∧ 第一类项数 = min 5 可征项数 ∧ 其他类项数 = min 3 可征项数。
- **第9条第3款**：增加项目数须具备特殊需要 ∧ 报同级人大常委会决定 ∧ 报全国人大常委会和国务院备案。

## 算例与边界

- 第1款：可征 4 项征税 3 项成立；征 4 项否定；可征 2 项征 1 项否定；排序否定则否定。
- 第2款：第一类可征 6 项征 5 项成立；征 6 项否定；其他类可征 4 项征 4 项否定；其他类征 2 项否定。
- 第3款：未增加视为未触发而成立；增加且三项条件均成立时成立；任一项否定时否定。

## 待法学复核的问题

1. **不足三项/五项时是否全部征收**：本模块按 `min` 处理，是否需有权解释确认。
2. **“第一类水污染物和其他类水污染物”**：与所附《应税污染物和当量值表》的对应。
3. **第3款“可以增加”**：增加项目数的上限及授权范围。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
