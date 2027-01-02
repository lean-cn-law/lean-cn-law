# 体育专业教育：体育法第89条

[English](../../en/topics/administrative/sports-professional-education.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ProfessionalSportsEducation.lean) · [映射分片](../../mapping/administrative/sports-professional-education.md)

《体育法》第89条规定：国家发展体育专业教育，鼓励有条件的高等学校培养教练员、裁判员、体育教师等各类体育专业人才，鼓励社会力量依法开展体育专业教育。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：专业教育、高校培养与社会力量办学的具体认定。

## 模型核到的边界

- **第89条**：国家发展体育专业教育 ∧ 鼓励有条件的高等学校培养各类体育专业人才 ∧ 鼓励社会力量依法开展体育专业教育。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“有条件的高等学校”**：条件与审批。
2. **“社会力量依法开展”**：办学许可与监管。

## 范围与验证

- 模型证明的是第89条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsEducation.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
