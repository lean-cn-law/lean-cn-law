# 不可抗力与意外事件：刑法第16条不构成犯罪的三要件

[English](../../en/topics/criminal/criminal-irresistible-or-unforeseeable-cause.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IrresistibleOrUnforeseeableCauseCrime.lean) · [映射分片](../../mapping/criminal/criminal-irresistible-or-unforeseeable-cause.md)

《刑法》第16条规定：行为在客观上虽然造成了损害结果，但是不是出于故意或者过失，而是由于不能抗拒或者不能预见的原因所引起的，不是犯罪。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十六条。
- 与既有模块不重复。
- 未纳入：“不能抗拒”“不能预见”“故意或者过失”的认定，第14条故意犯罪与第15条过失犯罪的要件。

## 模型核到的边界

- **第16条（不可抗力与意外事件）**：行为在客观上造成了损害结果 ∧ 不是出于故意或者过失 ∧ 由于不能抗拒或者不能预见的原因所引起的 → 不是犯罪。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“不能抗拒”**：认定标准。
2. **“不能预见”**：预见可能性标准。
3. **“不是出于故意或者过失”**：与第14条、第15条的衔接。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
