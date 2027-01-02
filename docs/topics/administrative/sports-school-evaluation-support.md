# 学校体育评价与体育行政部门支持：体育法第25条

[English](../../en/topics/administrative/sports-school-evaluation-support.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SchoolSportsEvaluationAndSupport.lean) · [映射分片](../../mapping/administrative/sports-school-evaluation-support.md)

《体育法》第25条规定：教育行政部门和学校应当将体育纳入学生综合素质评价范围，将达到国家学生体质健康标准要求作为教育教学考核的重要内容，培养学生体育锻炼习惯，提升学生体育素养。体育行政部门应当在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助，并配合教育行政部门推进学校运动队和高水平运动队建设。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：综合素质评价、体质健康标准、指导帮助与运动队建设的具体认定。

## 模型核到的边界

- **第25条**：将体育纳入综合素质评价 ∧ 将达到体质健康标准作为考核重要内容 ∧ 培养锻炼习惯 ∧ 提升体育素养 ∧ 体育行政部门提供指导帮助 ∧ 配合推进运动队建设。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“国家学生体质健康标准”**：标准版本与执行主体。
2. **“学校运动队和高水平运动队”**：认定与建设主体。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
