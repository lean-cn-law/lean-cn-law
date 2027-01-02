# 合格评定活动、合格评定程序与检验结果采信：进出口商品检验法第6条

[English](../../en/topics/economic/import-export-inspection-conformity-assessment.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean) · [映射分片](../../mapping/economic/import-export-inspection-conformity-assessment.md)

《进出口商品检验法》第6条规定强制检验的合格评定定义、程序范围、结果采信及检验机构目录管理。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：目录商品、技术规范、程序各项及采信、目录管理的具体认定。

## 模型核到的边界

- **第1款**：检验属于确定列入目录商品符合国家技术规范强制性要求的合格评定活动。
- **第2款**：合格评定程序包括所列各项及组合。
- **第3款**：商检机构可采信检验机构结果；国家商检部门对检验机构实行目录管理。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“国家技术规范的强制性要求”**：范围与更新。
2. **“采信检验机构的检验结果”**：采信条件与责任。
3. **“目录管理”**：检验机构进入退出机制。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
