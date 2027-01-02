# 运动员文化教育权利与义务教育保障：体育法第44条

[English](../../en/topics/administrative/sports-athlete-education-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/AthleteEducationRights.lean) · [映射分片](../../mapping/administrative/sports-athlete-education-rights.md)

《体育法》第44条规定：国家依法保障运动员接受文化教育的权利。体育行政部门、教育行政部门应当保障处于义务教育阶段的运动员完成义务教育。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：文化教育权利与义务教育保障的具体认定。

## 模型核到的边界

- **第44条**：国家依法保障运动员接受文化教育的权利 ∧ 体育、教育行政部门保障处于义务教育阶段的运动员完成义务教育。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“接受文化教育的权利”**：实现方式与场所。
2. **“处于义务教育阶段”**：年龄认定与学籍衔接。

## 范围与验证

- 模型证明的是第44条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.AthleteEducationRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteEducationRights.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
