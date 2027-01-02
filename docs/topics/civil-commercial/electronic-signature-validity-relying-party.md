# 证书有效期内完整准确及依赖方可证实了解：电子签名法第22条

[English](../../en/topics/civil-commercial/electronic-signature-validity-relying-party.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-validity-relying-party.md)

《电子签名法》第22条规定有效期内完整准确及依赖方可证实了解。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：有效期内完整准确及依赖方证实了解的具体认定。

## 模型核到的边界

- **第22条**：保证有效期内完整准确 ∧ 保证依赖方能够证实或了解。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“依赖方能够证实或者了解”**：提供的技术手段与信息披露。
2. **“其他有关事项”**：范围。

## 范围与验证

- 模型证明的是第22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ValidityAndRelyingPartyAccess`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ValidityAndRelyingPartyAccess.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
