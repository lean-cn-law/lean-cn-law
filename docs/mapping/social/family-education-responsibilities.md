## 《家庭教育促进法》第四条：家庭教育责任主体与支持

《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）第四条：未成年人的父母或者其他监护人负责实施家庭教育。国家和社会为家庭教育提供指导、支持和服务。国家工作人员应当带头树立良好家风，履行家庭教育责任。

模块 `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`，命名空间 `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`。与既有 `FamilyEducation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第1款 | 未成年人的父母或其他监护人 ∧ 负责实施家庭教育 → 第4条第1款要求成立。 | `art4_parent_guardian_responsibility_iff`, `art4_parent_guardian_responsibility_negated_iff`, `art4_parent_guardian_responsibility_edges` |
| 第4条第2款 | 国家提供指导支持服务 ∧ 社会提供指导支持服务 → 第4条第2款要求成立。 | `art4_state_society_support_iff`, `art4_state_society_support_negated_iff`, `art4_state_society_support_edges` |
| 第4条第3款 | 国家工作人员带头树立良好家风 ∧ 履行家庭教育责任 → 第4条第3款要求成立。 | `art4_state_staff_leading_role_iff`, `art4_state_staff_leading_role_negated_iff`, `art4_state_staff_leading_role_edges` |

**未纳入本模块。** 监护人范围、国家与社会指导支持、国家工作人员家风与责任的界定，均由外部规范或事实核定。

**适用说明。** 第4条分三款核验，均为两要件合取。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationResponsibilities.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_028/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/family-education-responsibilities.json`](../../../data/semantic_coverage/family-education-responsibilities.json)。
