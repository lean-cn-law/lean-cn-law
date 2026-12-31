## 《家庭教育促进法》第十三条：全国家庭教育宣传周

《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）第十三条：每年5月15日国际家庭日所在周为全国家庭教育宣传周。

模块 `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`，命名空间 `CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`。与既有 `FamilyEducation` 模块不重复。

模型以 `Ymd`（年月日）精确校验国际家庭日：`valid = true ∧ month = 5 ∧ day = 15`，并以该日所在周为宣传周的认定事实入参。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（宣传周） | 国际家庭日为有效公历日期且为5月15日 ∧ 该日所在周为全国家庭教育宣传周 → 第13条要求成立。 | `art13_family_education_week_iff`, `art13_family_education_week_negated_iff`, `art13_family_education_week_edges` |

**未纳入本模块。** 该日所在周的具体日期计算与宣传周活动安排，均由外部规范或事实核定。

**适用说明。** 第13条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.FamilyEducationWeek.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_028/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/family-education-week.json`](../../../data/semantic_coverage/family-education-week.json)。
