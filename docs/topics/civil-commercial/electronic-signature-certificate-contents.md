# 电子签名认证证书准确无误及七项载明内容：电子签名法第21条

[English](../../en/topics/civil-commercial/electronic-signature-certificate-contents.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-certificate-contents.md)

《电子签名法》第21条规定证书准确无误并载明七项内容。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：准确性及七项内容的具体认定。

## 模型核到的边界

- **准确性**：证书准确无误。
- **内容**：服务提供者名称、持有人名称、序列号、有效期、持有人验证数据、服务提供者电子签名、主管部门规定的其他内容。

## 算例与边界

- 准确性单要件；内容七项合取；按三值语义传播。

## 待法学复核的问题

1. **“准确无误”**：准确性判断标准。
2. **“规定的其他内容”**：部门规定范围。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.CertificateContents`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/CertificateContents.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
