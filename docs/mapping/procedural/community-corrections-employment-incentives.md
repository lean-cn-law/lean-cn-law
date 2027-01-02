## 《社区矫正法》第四十一条：就业岗位、职业技能培训与优惠政策

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：国家鼓励企业事业单位、社会组织为社区矫正对象提供就业岗位和职业技能培训。招用符合条件的社区矫正对象的企业，按照规定享受国家优惠政策。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives`，命名空间 `CnLaw.Semantics.CommunityCorrections.EmploymentIncentives`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第41条第一句（鼓励提供岗位培训） | 国家鼓励企业事业单位、社会组织 ∧ 为社区矫正对象提供就业岗位和职业技能培训 → 第41条第一款要求成立。 | `art41_employment_encouragement_iff`, `art41_employment_encouragement_negated_iff`, `art41_employment_encouragement_edges` |
| 第41条第二句（优惠政策） | 招用符合条件的社区矫正对象的企业 ∧ 按照规定享受国家优惠政策 → 第41条第二款要求成立。 | `art41_preferential_policy_iff`, `art41_preferential_policy_negated_iff`, `art41_preferential_policy_edges` |

**未纳入本模块。** “企业事业单位、社会组织”“就业岗位和职业技能培训”“符合条件的社区矫正对象”“按照规定”“国家优惠政策”的认定，均由外部规范或事实核定。

**适用说明。** 第41条两组规则均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第041条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-employment-incentives.json`](../../../data/semantic_coverage/community-corrections-employment-incentives.json)。
