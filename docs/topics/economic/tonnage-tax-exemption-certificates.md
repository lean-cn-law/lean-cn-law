# 免税或延长执照期限的证明文件：船舶吨税法第11条

[English](../../en/topics/economic/tonnage-tax-exemption-certificates.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/ExemptionCertificateRequirements.lean) · [映射分片](../../mapping/economic/tonnage-tax-exemption-certificates.md)

《船舶吨税法》第11条规定：符合本法第九条第一款第五项至第九项、第十条规定的船舶，应当提供海事部门、渔业船舶管理部门等部门、机构出具的具有法律效力的证明文件或者使用关系证明文件，申明免税或者延长吨税执照期限的依据和理由。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：船舶资格、证明文件与申明内容的具体认定。

## 模型核到的边界

- **第11条**：符合第9条第1款第5至9项或第10条规定 ∧ 提供法定证明文件或使用关系证明文件 ∧ 申明免税或延长执照期限依据和理由。

## 算例与边界

- 三要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“具有法律效力的证明文件”**：文件类型与出具权限。
2. **“使用关系证明文件”**：证明对象与审核标准。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/ExemptionCertificateRequirements.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
