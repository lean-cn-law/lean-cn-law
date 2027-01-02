# 认证认可监督管理部门实施认证管理：进出口商品检验法第23条

[English](../../en/topics/economic/import-export-inspection-certification-management.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean) · [映射分片](../../mapping/economic/import-export-inspection-certification-management.md)

《进出口商品检验法》第23条规定国务院认证认可监督管理部门根据国家统一认证制度对有关进出口商品实施认证管理。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：监督管理部门、国家统一认证制度及认证管理的具体认定。

## 模型核到的边界

- **第23条**：国务院认证认可监督管理部门根据国家统一认证制度实施认证管理。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“国家统一的认证制度”**：制度构成与范围。
2. **“有关的进出口商品”**：适用商品范围。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
