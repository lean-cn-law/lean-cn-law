# 青少年体育培训服务的引导和规范：体育法第37条

[English](../../en/topics/administrative/sports-youth-training-regulation.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/YouthSportsTrainingRegulation.lean) · [映射分片](../../mapping/administrative/sports-youth-training-regulation.md)

《体育法》第37条规定：体育行政部门会同有关部门引导和规范企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：引导和规范及体育培训服务的具体认定。

## 模型核到的边界

- **第37条**：体育行政部门会同有关部门引导和规范 ∧ 企业事业单位、社会组织和体育专业人员等为青少年提供体育培训等服务。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“引导和规范”**：行政指导与监管方式。
2. **“体育培训等服务”**：范围与资质要求。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.YouthSportsTrainingRegulation.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
