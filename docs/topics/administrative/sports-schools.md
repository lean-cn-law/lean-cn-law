# 体育运动学校：体育法第38条

[English](../../en/topics/administrative/sports-schools.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsSchools.lean) · [映射分片](../../mapping/administrative/sports-schools.md)

《体育法》第38条规定：各级各类体育运动学校应当对适龄学生依法实施义务教育，并根据国务院体育行政部门制定的教学训练大纲开展业余体育训练。教育行政部门应当将体育运动学校的文化教育纳入管理范围。各级人民政府应当在场地、设施、资金、人员等方面对体育运动学校予以支持。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：义务教育、教学训练大纲、文化教育管理与政府支持的具体认定。

## 模型核到的边界

- **第38条**：体育运动学校对适龄学生依法实施义务教育 ∧ 根据大纲开展业余体育训练 ∧ 教育行政部门将文化教育纳入管理范围 ∧ 各级人民政府在场地、设施、资金、人员等方面支持。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“教学训练大纲”**：大纲内容与审批程序。
2. **“等方面”**：政府支持范围。

## 范围与验证

- 模型证明的是第38条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsSchools`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSchools.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
