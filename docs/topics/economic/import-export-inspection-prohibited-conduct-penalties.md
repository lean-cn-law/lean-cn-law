# 禁止性行为、行政罚款与刑事责任：进出口商品检验法第33条

[English](../../en/topics/economic/import-export-inspection-prohibited-conduct-penalties.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean) · [映射分片](../../mapping/economic/import-export-inspection-prohibited-conduct-penalties.md)

《进出口商品检验法》第33条规定掺杂掺假、以假充真、以次充好、以不合格冒充合格的行政责任（责令停止、没收违法所得、货值50%至3倍罚款）及刑事责任。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：四种行为、责令、没收、货值与罚款数额及犯罪构成的具体认定。

## 模型核到的边界

- **四种行为**：任一成立即触发。
- **行政责任**：责令停止进出口 ∧ 没收违法所得 ∧ 罚款在货值50%至3倍之间。
- **刑事责任**：构成犯罪时依法追究。

## 算例与边界

- 货值100分：罚款50分成立、49分否定、300分成立、301分否定；货值201分罚款100分否定（低于50%）。
- 条件式：未从事禁止性行为时行政责任模型成立；构成犯罪未追究时否定；部分未定未定时未定。

## 待法学复核的问题

1. **“掺杂掺假、以假充真、以次充好”**：四种行为界分。
2. **“货值金额”**：计算基准。
3. **“构成犯罪的，依法追究刑事责任”**：罪名衔接（如生产、销售伪劣商品罪）。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
