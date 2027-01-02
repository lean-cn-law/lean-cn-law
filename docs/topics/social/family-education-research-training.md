# 家庭教育研究与专业人才培养：家庭教育促进法第11条

[English](../../en/topics/social/family-education-research-training.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResearchAndTraining.lean) · [映射分片](../../mapping/social/family-education-research-training.md)

《家庭教育促进法》第11条规定：国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：研究鼓励、高校课程、学科建设、人才培养与人员培训的具体认定。

## 模型核到的边界

- **第11条**：鼓励研究 ∧ 鼓励高校开设课程 ∧ 支持加强学科建设 ∧ 培养专业人才 ∧ 开展人员培训。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“家庭教育专业课程”**：课程设置标准。
2. **“家庭教育服务人员培训”**：培训主体与资质。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResearchAndTraining`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResearchAndTraining.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
