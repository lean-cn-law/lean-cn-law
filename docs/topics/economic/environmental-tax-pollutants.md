# 应税污染物定义：环境保护税法第3条

[English](../../en/topics/economic/environmental-tax-pollutants.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean) · [映射分片](../../mapping/economic/environmental-tax-pollutants.md)

《环境保护税法》第3条规定应税污染物的四类法定范围：大气污染物、水污染物、固体废物和噪声，由所附两张税目及当量表确定。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：具体污染物是否落入附表税目与当量值范围的认定。

## 模型核到的边界

- **第3条**：大气污染物 ∧ 水污染物 ∧ 固体废物 ∧ 噪声 均属于附表规定的应税污染物。

## 算例与边界

- 四类全成立时成立；任一类否定时否定；任一类未定时未定。

## 待法学复核的问题

1. **“噪声”**：是否包括工业噪声、建筑施工噪声、交通运输噪声等具体类型及与噪声污染防治法的衔接。
2. **“规定”**：附表之外能否通过解释扩大应税污染物范围。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutants.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
