# 家庭教育责任主体与支持：家庭教育促进法第4条

[English](../../en/topics/social/family-education-responsibilities.md) · [Lean 模型](../../../CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResponsibilities.lean) · [映射分片](../../mapping/social/family-education-responsibilities.md)

《家庭教育促进法》第4条规定：未成年人的父母或者其他监护人负责实施家庭教育。国家和社会为家庭教育提供指导、支持和服务。国家工作人员应当带头树立良好家风，履行家庭教育责任。

## 法源与范围

- 《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）。
- 与既有 `FamilyEducation` 模块不重复。
- 未纳入：监护人范围、国家与社会指导支持、国家工作人员家风与责任的界定。

## 模型核到的边界

- **第4条第1款**：未成年人的父母或其他监护人 ∧ 负责实施家庭教育。
- **第4条第2款**：国家提供指导支持服务 ∧ 社会提供指导支持服务。
- **第4条第3款**：国家工作人员带头树立良好家风 ∧ 履行家庭教育责任。

## 算例与边界

- 三款分别建模，均为两要件合取。

## 待法学复核的问题

1. **“负责实施家庭教育”**：共同监护与委托照护情形。
2. **“国家工作人员应当带头”**：义务性质与责任后果。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/FamilyEducation/FamilyEducationResponsibilities.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
