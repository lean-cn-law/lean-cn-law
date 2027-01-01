# 全国家庭教育宣传周：家庭教育促进法第13条

[English](../../en/topics/social/family-education-week.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationWeek.lean) · [映射分片](../../mapping/social/family-education-week.md)

《家庭教育促进法》第13条规定：每年5月15日国际家庭日所在周为全国家庭教育宣传周。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：该日所在周的具体日期计算与宣传周活动安排。

## 模型核到的边界

- **第13条**：国际家庭日为有效公历日期且为5月15日 ∧ 该日所在周为全国家庭教育宣传周。

## 算例与边界

- 日期校验：`⟨2026,5,15⟩` 成立；`⟨2026,5,14⟩` 否定。

## 待法学复核的问题

1. **“所在周”**：周起止日计算规则（周一至周日等）。
2. **“宣传周”**：活动组织主体与内容。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/FamilyEducationWeek.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
