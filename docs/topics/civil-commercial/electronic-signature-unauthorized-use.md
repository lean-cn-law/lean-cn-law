# 伪造、冒用、盗用他人电子签名的刑事责任与民事责任：电子签名法第32条

[English](../../en/topics/civil-commercial/electronic-signature-unauthorized-use.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-unauthorized-use.md)

《电子签名法》第32条规定伪造、冒用、盗用他人电子签名的刑事与民事责任。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：三类行为、犯罪构成、损失及民事责任的具体认定。

## 模型核到的边界

- **三类行为**：伪造、冒用、盗用他人电子签名任一成立。
- **刑事责任**：未构成犯罪 ∨ 构成犯罪时依法追究。
- **民事责任**：未造成损失 ∨ 依法承担。

## 算例与边界

- 三类行为任一成立即成立；均否定时否定。
- 刑责、民责条件式按三值语义展开。

## 待法学复核的问题

1. **“伪造、冒用、盗用”**：三类行为界分。
2. **“构成犯罪的，依法追究刑事责任”**：罪名衔接。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
