# 青少年和学校体育活动促进计划：体育法第24条

[English](../../en/topics/administrative/sports-youth-sports-promotion-plan.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/YouthSportsPromotionPlan.lean) · [映射分片](../../mapping/administrative/sports-youth-sports-promotion-plan.md)

《体育法》第24条规定：国家实行青少年和学校体育活动促进计划，健全青少年和学校体育工作制度，培育、增强青少年体育健身意识，推动青少年和学校体育活动的开展和普及，促进青少年身心健康和体魄强健。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项要求与青少年身心健康的具体认定。

## 模型核到的边界

- **第24条**：实行促进计划 ∧ 健全工作制度 ∧ 培育增强健身意识 ∧ 推动活动开展和普及 ∧ 促进身心健康和体魄强健。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“促进计划”**：计划层级与内容。
2. **“体育健身意识”**：培育效果的评价标准。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsPromotionPlan.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
