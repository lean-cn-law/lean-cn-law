# 审查数据电文证据真实性应考虑的因素：电子签名法第8条

[English](../../en/topics/civil-commercial/electronic-signature-authenticity-factors.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-authenticity-factors.md)

《电子签名法》第8条规定审查数据电文证据真实性应考虑的四项因素。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：各方法可靠性及其他相关因素的具体认定。

## 模型核到的边界

- **第8条**：生成储存传递方法可靠性 ∧ 内容完整性方法可靠性 ∧ 鉴别发件人方法可靠性 ∧ 其他相关因素。

## 算例与边界

- 四项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“可靠性”**：判断标准。
2. **“其他相关因素”**：开放式兜底范围。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
