# 境外电子认证服务提供者证书的同等法律效力：电子签名法第26条

[English](../../en/topics/civil-commercial/electronic-signature-overseas-recognition.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-overseas-recognition.md)

《电子签名法》第26条规定经核准后境外电子认证服务提供者证书与境内证书具有同等法律效力。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：核准、协议或对等原则及同等法律效力的具体认定。

## 模型核到的边界

- **第26条**：未经核准 ∨ 境外证书与境内证书具有同等法律效力。

## 算例与边界

- 未经核准时成立；经核准且同等效力时成立；经核准而不同等效力时否定；核准未定且不同等效力时未定。

## 待法学复核的问题

1. **“有关协议或者对等原则”**：核准依据。
2. **“同等的法律效力”**：效力范围。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.OverseasCertificateRecognition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/OverseasCertificateRecognition.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
