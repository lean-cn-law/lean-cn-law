# 其他检验机构实施检验的衔接：进出口商品检验法第9条

[English](../../en/topics/economic/import-export-inspection-other-institutions.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean) · [映射分片](../../mapping/economic/import-export-inspection-other-institutions.md)

《进出口商品检验法》第9条规定法律、行政法规规定由其他检验机构检验的，依照有关法律、行政法规办理。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：法律行政法规依据、其他检验机构及办理的具体认定。

## 模型核到的边界

- **第9条**：法律行政法规规定由其他机构检验 ∧ 依照有关规定办理。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“其他检验机构”**：机构范围与资质。
2. **“依照有关法律、行政法规的规定办理”**：特别法适用的衔接。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
