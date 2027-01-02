# 立法目的：红十字会法第1条

[English](../../en/topics/social/red-cross-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean) · [映射分片](../../mapping/social/red-cross-purpose.md)

《红十字会法》第1条规定：为了保护人的生命和健康，维护人的尊严，发扬人道主义精神，促进和平进步事业，保障和规范红十字会依法履行职责，制定本法。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 与既有 `RedCrossSociety` 模块不重复。
- 未纳入：五项目的实现及具体认定。

## 模型核到的边界

- **第1条**：保护人的生命和健康 ∧ 维护人的尊严 ∧ 发扬人道主义精神 ∧ 促进和平进步事业 ∧ 保障和规范红十字会依法履行职责。

## 算例与边界

- 五项目的全部成立时成立；任一目的否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“人的尊严”**：目的条款的解释作用。
2. **“保障和规范红十字会依法履行职责”**：与后续具体条款的关系。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Purpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
