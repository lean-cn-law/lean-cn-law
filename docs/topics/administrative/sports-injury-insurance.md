# 学生体育活动意外伤害保险与安全风险防控：体育法第33条

[English](../../en/topics/administrative/sports-injury-insurance.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsInjuryInsurance.lean) · [映射分片](../../mapping/administrative/sports-injury-insurance.md)

《体育法》第33条规定：国家建立健全学生体育活动意外伤害保险机制。教育行政部门和学校应当做好学校体育活动安全管理和运动伤害风险防控。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：保险机制及安全管理、风险防控的具体认定。

## 模型核到的边界

- **第33条**：国家建立健全学生体育活动意外伤害保险机制 ∧ 教育行政部门和学校做好安全管理和运动伤害风险防控。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“意外伤害保险机制”**：保险类型与赔付范围。
2. **“风险防控”**：安全管理制度与责任划分。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsInjuryInsurance.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
