# 检验原则与必须实施检验的商品目录：进出口商品检验法第4条

[English](../../en/topics/economic/import-export-inspection-catalogue-principles.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean) · [映射分片](../../mapping/economic/import-export-inspection-catalogue-principles.md)

《进出口商品检验法》第4条规定检验依据五项原则，由国家商检部门制定调整目录并公布实施。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：五项原则内容及目录制定、调整、公布实施的具体认定。

## 模型核到的边界

- **第4条**：五项原则（人类健康安全、动植物生命健康、环境、防止欺诈、国家安全）∧ 国家商检部门制定调整目录并公布实施。

## 算例与边界

- 六项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“防止欺诈行为”**：范围。
2. **“必须实施检验的进出口商品目录”**：目录制定调整程序与公布形式。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
