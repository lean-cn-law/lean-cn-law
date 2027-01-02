# 列入目录出口商品的出厂前质量监督管理和检验：进出口商品检验法第20条

[English](../../en/topics/economic/import-export-inspection-pre-release-quality.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean) · [映射分片](../../mapping/economic/import-export-inspection-pre-release-quality.md)

《进出口商品检验法》第20条规定商检机构根据便利对外贸易需要，可以按国家规定对列入目录出口商品进行出厂前质量监督管理和检验。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：列入目录出口商品、贸易便利需要及出厂前质量监管检验的具体认定；“可以”为授权性规范。

## 模型核到的边界

- **第20条**：不属列入目录出口商品 ∨ 商检机构可按国家规定进行出厂前质量监督管理和检验。

## 算例与边界

- 非列入目录商品或列入目录且可进行时成立；列入目录且不得进行时否定；列入目录未定且不得进行时未定。

## 待法学复核的问题

1. **“出厂前的质量监督管理和检验”**：范围与对象。
2. **“便利对外贸易的需要”**：裁量标准。

## 范围与验证

- 模型证明的是第20条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
