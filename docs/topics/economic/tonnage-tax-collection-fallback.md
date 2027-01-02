# 吨税征收的补充适用：船舶吨税法第20条

[English](../../en/topics/economic/tonnage-tax-collection-fallback.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/TaxCollectionFallback.lean) · [映射分片](../../mapping/economic/tonnage-tax-collection-fallback.md)

《船舶吨税法》第20条规定：吨税的征收，本法未作规定的，依照有关税收征收管理的法律、行政法规的规定执行。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：征收事项、本法无规定与补充适用的具体认定。

## 模型核到的边界

- **第20条**：吨税征收 ∧ 本法未作规定 ∧ 依照税收征收管理法律行政法规执行。

## 算例与边界

- 三要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“本法未作规定”**：补充适用边界。
2. **“税收征收管理的法律、行政法规”**：具体规范范围。

## 范围与验证

- 模型证明的是第20条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/TaxCollectionFallback.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
