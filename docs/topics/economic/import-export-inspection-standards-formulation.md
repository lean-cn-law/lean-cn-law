# 目录商品检验依据、强制性要求制定与国外标准参照：进出口商品检验法第7条

[English](../../en/topics/economic/import-export-inspection-standards-formulation.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean) · [映射分片](../../mapping/economic/import-export-inspection-standards-formulation.md)

《进出口商品检验法》第7条规定目录商品按国家技术规范强制性要求检验；尚未制定的应依法及时制定；未制定之前可参照指定国外标准检验。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：目录商品、国家技术规范要求、及时制定及国外标准指定的具体认定。

## 模型核到的边界

- **第一句**：列入目录商品按国家技术规范强制性要求检验。
- **第二句**：尚未制定 → 依法及时制定（条件式）。
- **第三句**：未制定之前可参照国家商检部门指定国外标准检验（条件式）。

## 算例与边界

- 第二、三句：条件否定时成立；条件成立且相应义务/权限成立时成立；条件成立而未成立时否定；条件未定且未成立时未定。

## 待法学复核的问题

1. **“国家技术规范的强制性要求”**：尚未制定的过渡安排。
2. **“国家商检部门指定的国外有关标准”**：指定标准范围与效力。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
