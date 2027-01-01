# 对复验结论或处罚决定不服的救济：进出口商品检验法第28条

[English](../../en/topics/economic/import-export-inspection-remedies-decisions.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean) · [映射分片](../../mapping/economic/import-export-inspection-remedies-decisions.md)

《进出口商品检验法》第28条规定对复验结论或处罚决定不服的，可以依法申请行政复议或向人民法院提起诉讼。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：复验结论、处罚决定、行政复议或诉讼的具体认定；“可以”为授权性规范。

## 模型核到的边界

- **第28条**：未不服 ∨ 可依法申请行政复议或提起诉讼。

## 算例与边界

- 不服且可复议或诉讼时成立；不服且不可时否定；不服未定且不可时未定。

## 待法学复核的问题

1. **“复验结论”**：复验程序与结论效力。
2. **“可以依法申请行政复议，也可以依法向人民法院提起诉讼”**：复议与诉讼选择关系。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
