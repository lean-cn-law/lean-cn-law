# 检验和检验鉴定业务的收费：进出口商品检验法第37条

[English](../../en/topics/economic/import-export-inspection-fee-collection.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean) · [映射分片](../../mapping/economic/import-export-inspection-fee-collection.md)

《进出口商品检验法》第37条规定商检机构和其他检验机构依照本法实施检验办理检验鉴定业务，依照国家有关规定收取费用。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：实施检验鉴定业务及收费规定的具体认定。

## 模型核到的边界

- **第37条**：依本法实施检验办理鉴定业务 ∧ 依照国家有关规定收费。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“检验鉴定业务”**：业务范围。
2. **“依照国家有关规定收取费用”**：收费规范与标准。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
