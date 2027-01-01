# 政务活动和其他社会活动中使用电子签名数据电文的具体办法：电子签名法第35条

[English](../../en/topics/civil-commercial/electronic-signature-government-measures.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-government-measures.md)

《电子签名法》第35条规定国务院或规定部门可制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：制定主体与具体办法内容；“可以”为授权性规范。

## 模型核到的边界

- **第35条**：国务院或国务院规定部门依据本法制定具体办法。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“国务院规定的部门”**：部门范围。
2. **“政务活动和其他社会活动”**：适用范围。

## 范围与验证

- 模型证明的是第35条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
