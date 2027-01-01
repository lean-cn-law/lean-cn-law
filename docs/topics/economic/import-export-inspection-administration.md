# 国家商检部门与地方商检机构：进出口商品检验法第2条

[English](../../en/topics/economic/import-export-inspection-administration.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean) · [映射分片](../../mapping/economic/import-export-inspection-administration.md)

《进出口商品检验法》第2条规定国务院设立国家商检部门主管全国工作，各地商检机构管理所辖地区工作。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：机构设立、主管范围及所辖地区管理工作的具体认定。

## 模型核到的边界

- **第一句**：国务院设立国家商检部门并主管全国进出口商品检验工作。
- **第二句**：各地商检机构管理所辖地区进出口商品检验工作。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“国家商检部门设在各地的商检机构”**：设立层级与隶属关系。
2. **“所辖地区”**：辖区划分。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean --check-downstream`：生成 4 个候选（4 有效、0 无效），拦截 4/4，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
