# 吨税税款、滞纳金、罚款以人民币计算：船舶吨税法第19条

[English](../../en/topics/economic/tonnage-tax-currency.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/CurrencyDenomination.lean) · [映射分片](../../mapping/economic/tonnage-tax-currency.md)

《船舶吨税法》第19条规定：吨税税款、税款滞纳金、罚款以人民币计算。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：税款、滞纳金与罚款的金额与计价币种的具体认定。

## 模型核到的边界

- **第19条**：吨税税款以人民币计算 ∧ 税款滞纳金以人民币计算 ∧ 罚款以人民币计算。

## 算例与边界

- 三要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“以人民币计算”**：外币折算规则。
2. **“罚款”**：罚款幅度与程序。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/CurrencyDenomination.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
