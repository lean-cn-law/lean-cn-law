# 单项体育协会维护会员权益：体育法第66条

[English](../../en/topics/administrative/sports-association-member-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AssociationMemberRights.lean) · [映射分片](../../mapping/administrative/sports-association-member-rights.md)

《体育法》第66条规定：单项体育协会应当依法维护会员的合法权益，积极向有关单位反映会员的意见和建议。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：会员合法权益与意见反映的具体认定。

## 模型核到的边界

- **第66条**：单项体育协会依法维护会员合法权益 ∧ 积极向有关单位反映会员的意见和建议。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“会员合法权益”**：会员权利类型与救济。
2. **“有关单位”**：反映渠道与反馈义务。

## 范围与验证

- 模型证明的是第66条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AssociationMemberRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationMemberRights.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
