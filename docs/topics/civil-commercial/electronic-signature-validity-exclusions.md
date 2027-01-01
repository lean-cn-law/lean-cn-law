# 约定使用电子签名的法律效力与不适用文书：电子签名法第3条

[English](../../en/topics/civil-commercial/electronic-signature-validity-exclusions.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-validity-exclusions.md)

《电子签名法》第3条规定约定使用、不得仅因形式否定法律效力及三类排除文书。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：约定使用、形式否定及排除文书的具体认定。

## 模型核到的边界

- **第1款**：当事人可以约定使用或不使用电子签名、数据电文。
- **第2款**：未约定使用 ∨ 不因电子形式而仅因此否定法律效力。
- **第3款**：人身关系、停止供水供热供气等公用事业服务、其他法定不适用情形之一。

## 算例与边界

- 第2款条件式按三值展开；第3款三项任一成立即成立，均否定时否定。

## 待法学复核的问题

1. **“仅因为其采用电子签名、数据电文的形式”**：形式否定的范围。
2. **“其他情形”**：法律行政法规规定范围。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
