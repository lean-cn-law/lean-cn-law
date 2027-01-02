# 认证机构按协议或受托质量认证与质量认证标志：进出口商品检验法第24条

[English](../../en/topics/economic/import-export-inspection-certification-mark.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean) · [映射分片](../../mapping/economic/import-export-inspection-certification-mark.md)

《进出口商品检验法》第24条规定认证机构按协议或受托进行质量认证，准许在认证合格商品上使用质量认证标志。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：协议、外国委托、认证机构及标志的具体认定；“可以”为授权性规范。

## 模型核到的边界

- **第24条**：按协议或受托开展质量认证 ∧ 准许在认证合格商品上使用质量认证标志。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“协议或者接受外国有关机构的委托”**：两种合作模式关系。
2. **“质量认证标志”**：标志管理与使用规范。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
