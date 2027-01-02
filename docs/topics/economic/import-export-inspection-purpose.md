# 立法目的：进出口商品检验法第1条

[English](../../en/topics/economic/import-export-inspection-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean) · [映射分片](../../mapping/economic/import-export-inspection-purpose.md)

《进出口商品检验法》第1条规定加强进出口商品检验工作、规范检验行为、维护社会公共利益和各方合法权益、促进对外经贸关系顺利发展。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：四项目的的具体认定。

## 模型核到的边界

- **第1条**：加强检验工作 ∧ 规范检验行为 ∧ 维护公共利益与各方权益 ∧ 促进对外经贸关系发展。

## 算例与边界

- 四项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“社会公共利益”**：范围界定。
2. **“有关各方的合法权益”**：主体范围。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
