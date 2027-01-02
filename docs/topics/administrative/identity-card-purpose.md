# 立法目的：居民身份证法第1条

[English](../../en/topics/administrative/identity-card-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IdentityCard/Purpose.lean) · [映射分片](../../mapping/administrative/identity-card-purpose.md)

《居民身份证法》第1条规定：为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。

## 法源与范围

- 《中华人民共和国居民身份证法》（cn_04_042，2011-10-29 修正，2012-01-01 施行）。
- 与既有 `IdentityCard` 模块不重复。
- 未纳入：四项目的的具体认定。

## 模型核到的边界

- **第1条**：证明居住在境内的公民身份 ∧ 保障公民合法权益 ∧ 便利社会活动 ∧ 维护社会秩序。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“证明身份”**：身份证明用途范围。
2. **“社会活动”**：便利措施的具体化。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IdentityCard.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.IdentityCard.Purpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
