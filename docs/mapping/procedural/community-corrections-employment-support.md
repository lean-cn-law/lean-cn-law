## 《社区矫正法》第三十七条：职业技能培训、就业指导与在校学生学业帮扶

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构可以协调有关部门和单位，依法对就业困难的社区矫正对象开展职业技能培训、就业指导，帮助社区矫正对象中的在校学生完成学业。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport`，命名空间 `CnLaw.Semantics.CommunityCorrections.EmploymentSupport`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条（就业帮扶） | 协调有关部门和单位 ∧ 就业困难 ∧ 开展职业技能培训 ∧ 就业指导 → 第37条就业帮扶要求成立。 | `art37_employment_support_iff`, `art37_employment_support_negated_iff`, `art37_employment_support_edges` |
| 第37条（学业帮扶） | 社区矫正对象中的在校学生 ∧ 帮助完成学业 → 第37条学业帮扶要求成立。 | `art37_student_support_iff`, `art37_student_support_negated_iff`, `art37_student_support_edges` |

**未纳入本模块。** “协调有关部门和单位”“就业困难”“职业技能培训、就业指导”“在校学生”“完成学业”的认定，均由外部规范或事实核定。

**适用说明。** 第37条就业帮扶为四要件合取，学业帮扶为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentSupport.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-employment-support.json`](../../../data/semantic_coverage/community-corrections-employment-support.json)。
