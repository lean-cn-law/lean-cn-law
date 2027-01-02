# 立法目的：律师法第1条

[English](../../en/topics/administrative/lawyer-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/LawyerPurpose.lean) · [映射分片](../../mapping/administrative/lawyer-purpose.md)

《律师法》第1条规定：为了完善律师制度，规范律师执业行为，保障律师依法执业，发挥律师在社会主义法治建设中的作用，根据宪法，制定本法。

## 法源与范围

- 《中华人民共和国律师法》（cn_04_027，2026-08-28 第四次修正，2026-09-01 施行）。
- 与既有 `LawyersAndNotarization` 模块不重复。
- 未纳入：五项目的的具体认定。

## 模型核到的边界

- **第1条**：完善律师制度 ∧ 规范律师执业行为 ∧ 保障律师依法执业 ∧ 发挥律师在社会主义法治建设中的作用 ∧ 根据宪法。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“发挥律师在社会主义法治建设中的作用”**：具体内涵。
2. **“根据宪法”**：合宪性解释边界。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
