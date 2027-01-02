# 青少年体育活动与健康防控：体育法第36条

[English](../../en/topics/administrative/sports-youth-health-prevention.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/YouthHealthPrevention.lean) · [映射分片](../../mapping/administrative/sports-youth-health-prevention.md)

《体育法》第36条规定：教育行政部门、体育行政部门和学校应当组织、引导青少年参加体育活动，预防和控制青少年近视、肥胖等不良健康状况，家庭应当予以配合。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：组织引导、健康防控与家庭配合的具体认定。

## 模型核到的边界

- **第36条**：教育、体育行政部门和学校组织、引导青少年参加体育活动 ∧ 预防和控制青少年近视、肥胖等不良健康状况 ∧ 家庭予以配合。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“等不良健康状况”**：范围。
2. **“家庭应当予以配合”**：配合义务的表现。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthHealthPrevention.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
