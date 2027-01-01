# 黑土地保护规划：黑土地保护法第10条

[English](../../en/topics/ecology/black-soil-planning-system.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean) · [映射分片](../../mapping/ecology/black-soil-planning-system.md)

《黑土地保护法》第10条分三款规定规划纳入、国土空间规划衔接及黑土地保护规划编制、内容与公布。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：规划纳入、布局、编制、衔接及公布的具体认定。

## 模型核到的边界

- **第10条第1款**：黑土地保护工作纳入国民经济和社会发展规划 ∧ 县级以上政府落实纳入职责。
- **第10条第2款**：充分考虑保护黑土地及周边生态环境 ∧ 合理布局各类用途土地 ∧ 利于水蚀风蚀预防治理。
- **第10条第3款**：调查监测为基础编制规划 ∧ 体现整体集中连片治理 ∧ 明确范围目标任务技术模式保障措施等 ∧ 遏制退化 ∧ 提升质量 ∧ 改善生态 ∧ 与国土空间规划衔接 ∧ 落实到具体地块 ∧ 向社会公布。

## 算例与边界

- 各款所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“国民经济和社会发展规划”**：与五年规划纲要及年度计划的关系。
2. **第3款“与国土空间规划相衔接”**：衔接冲突时的优先顺序与协调机制。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.PlanningSystem`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PlanningSystem.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
