# 施行日期：家庭教育促进法第55条

[English](../../en/topics/social/family-education-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationCommencement.lean) · [映射分片](../../mapping/social/family-education-commencement.md)

《家庭教育促进法》第55条规定：本法自2022年1月1日起施行。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：施行日期效力的具体认定。

## 模型核到的边界

- **第55条**：本法自2022年1月1日起施行。

## 算例与边界

- 单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **施行衔接**：与其他法律、规范的衔接。

## 范围与验证

- 模型证明的是第55条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationCommencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/FamilyEducationCommencement.lean --check-downstream`：生成 2 个候选（2 有效、0 无效），拦截 2/2，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
