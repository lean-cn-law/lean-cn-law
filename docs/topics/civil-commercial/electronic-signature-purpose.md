# 立法目的：电子签名法第1条

[English](../../en/topics/civil-commercial/electronic-signature-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Purpose.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-purpose.md)

《电子签名法》第1条规定规范电子签名行为、确立法律效力、维护有关各方合法权益三项目的。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正，原施行日期见第三十六条）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：三项目的的具体认定。

## 模型核到的边界

- **第1条**：规范行为 ∧ 确立法律效力 ∧ 维护合法权益。

## 算例与边界

- 三项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“电子签名行为”**：规范对象。
2. **“法律效力”**：效力含义。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Purpose.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
