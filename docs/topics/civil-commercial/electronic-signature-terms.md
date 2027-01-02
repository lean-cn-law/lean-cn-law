# 电子签名人、依赖方、认证证书、制作数据与验证数据的定义：电子签名法第34条

[English](../../en/topics/civil-commercial/electronic-signature-terms.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-terms.md)

《电子签名法》第34条界定五项用语。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块及第2条定义模块不重复。
- 未纳入：五项用语的具体认定。

## 模型核到的边界

- **第34条**：五项用语含义均符合本条定义。

## 算例与边界

- 五项全部成立时成立；任一项否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“可靠地联系起来”**：联系可靠程度。
2. **“包括代码、口令、算法或者公钥等”**：验证数据范围。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
