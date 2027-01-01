# 工作人员违法失职的行政处分与刑事责任：进出口商品检验法第36条

[English](../../en/topics/economic/import-export-inspection-staff-misconduct-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean) · [映射分片](../../mapping/economic/import-export-inspection-staff-misconduct-liability.md)

《进出口商品检验法》第36条规定三类违法失职行为的行政处分与刑事责任。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：三类行为、行政处分及犯罪构成的具体认定。

## 模型核到的边界

- **三类行为**：滥用职权故意刁难、徇私舞弊伪造检验结果、玩忽职守延误检验出证任一成立。
- **行政处分**：无行为 ∨ 依法给予行政处分。
- **刑事责任**：未构成犯罪 ∨ 依法追究刑事责任。

## 算例与边界

- 三类行为任一成立即成立；均否定时否定。
- 行政处分、刑事责任条件式按三值语义展开。

## 待法学复核的问题

1. **“故意刁难”与“伪造检验结果”**：行为认定。
2. **“构成犯罪的，依法追究刑事责任”**：罪名衔接。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
