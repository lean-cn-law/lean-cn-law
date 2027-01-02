# 电子签名第三方认证服务：电子签名法第16条

[English](../../en/topics/civil-commercial/electronic-signature-third-party-certification.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-third-party-certification.md)

《电子签名法》第16条规定需要第三方认证的，由依法设立的电子认证服务提供者提供认证服务。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：是否需要第三方认证及服务提供者依法设立的具体认定。

## 模型核到的边界

- **第16条**：不需要第三方认证 ∨ 由依法设立的电子认证服务提供者提供认证服务。

## 算例与边界

- 不需要认证时成立；需要认证且由依法设立提供者提供时成立；需要认证而未由依法设立提供者提供时否定；需要认证未定且未由依法设立提供者提供时未定。

## 待法学复核的问题

1. **“依法设立”**：许可条件见后条。
2. **“电子认证服务提供者”**：范围。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ThirdPartyCertification`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ThirdPartyCertification.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
