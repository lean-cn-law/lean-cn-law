# 电子签名与数据电文的定义：电子签名法第2条

[English](../../en/topics/civil-commercial/electronic-signature-definitions.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-definitions.md)

《电子签名法》第2条界定电子签名与数据电文。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：电子形式、身份识别、认可内容及手段的具体认定。

## 模型核到的边界

- **第1款**：电子形式所含所附 ∧ 识别签名人身份 ∧ 表明认可其中内容。
- **第2款**：电子光学磁或类似手段生成发送接收储存的信息。

## 算例与边界

- 第1款三项合取；第2款单要件；按三值语义传播。

## 待法学复核的问题

1. **“识别签名人身份”**：身份识别程度。
2. **“类似手段”**：手段范围。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
