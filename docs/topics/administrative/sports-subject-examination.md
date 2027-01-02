# 体育科目学业水平考试：体育法第29条

[English](../../en/topics/administrative/sports-subject-examination.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SportsSubjectExamination.lean) · [映射分片](../../mapping/administrative/sports-subject-examination.md)

《体育法》第29条规定：国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：考试范围、考核机制与特殊体质学生考虑的认定。

## 模型核到的边界

- **第29条**：将体育科目纳入初中、高中学业水平考试范围 ∧ 建立符合学科特点的考核机制 ∧ 对病残等特殊体质学生考核充分考虑其身体状况。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“符合学科特点的考核机制”**：内容与评价标准。
2. **“充分考虑其身体状况”**：认定与程序。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsSubjectExamination.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
