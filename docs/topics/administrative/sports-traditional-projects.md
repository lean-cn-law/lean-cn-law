# 传统体育项目与少数民族传统体育运动会：体育法第8条

[English](../../en/topics/administrative/sports-traditional-projects.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/TraditionalSports.lean) · [映射分片](../../mapping/administrative/sports-traditional-projects.md)

《体育法》第8条规定：国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新，定期举办少数民族传统体育运动会。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：传统体育项目范围、五项活动及“定期”频率的具体认定。

## 模型核到的边界

- **第8条**：国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新 ∧ 定期举办少数民族传统体育运动会。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“优秀”**：评价标准。
2. **“定期举办”**：举办周期。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.TraditionalSports`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.TraditionalSports.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
