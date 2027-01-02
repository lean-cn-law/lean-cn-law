# 认证相关信息保存及至少五年保存期限：电子签名法第24条

[English](../../en/topics/civil-commercial/electronic-signature-information-retention.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-information-retention.md)

《电子签名法》第24条规定妥善保存认证相关信息且保存期限至少证书失效后五年。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：妥善保存及起算点的具体认定。

## 模型核到的边界

- **第24条**：妥善保存认证相关信息 ∧ 保存期限至少证书失效后五年（`≥ 5` 年）。

## 算例与边界

- 第5年成立、第4年否定、第6年成立；保存不当或期限不足时否定；保存状态未定且期限至少五年时未定。

## 待法学复核的问题

1. **“证书失效后五年”**：起算点与期间计算。
2. **“妥善保存”**：保存方式与安全要求。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
