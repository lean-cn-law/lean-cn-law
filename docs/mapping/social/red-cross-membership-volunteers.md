## 《红十字会法》第三条：会员、团体会员、志愿服务与青少年工作

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第三条分四款规定个人会员、团体会员、志愿服务鼓励与学校红十字青少年工作。

模块 `CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条第1款（个人会员） | 中国公民 ∧ 承认章程并缴纳会费 ∧ 自愿参加 → 第1款要求成立。 | `art3_individual_membership_iff`, `art3_individual_membership_negated_iff`, `art3_individual_membership_edges` |
| 第3条第2款（团体会员） | 企业、事业单位及有关团体 ∧ 通过申请 ∧ 成为团体会员 → 第2款要求成立。 | `art3_group_membership_iff`, `art3_group_membership_negated_iff`, `art3_group_membership_edges` |
| 第3条第3款（志愿服务） | 国家鼓励自然人、法人以及其他组织参与红十字志愿服务 → 第3款要求成立。 | `art3_volunteer_encouragement_iff`, `art3_volunteer_encouragement_negated_iff`, `art3_volunteer_encouragement_edges` |
| 第3条第4款（青少年工作） | 国家支持在学校开展红十字青少年工作 → 第4款要求成立。 | `art3_youth_work_support_iff`, `art3_youth_work_support_negated_iff`, `art3_youth_work_support_edges` |

**未纳入本模块。** 公民身份、章程承认、会费缴纳、申请、团体会员、鼓励支持举措的具体认定，均由外部事实或有权解释核定；“可以自愿参加”“可以成为”为裁量性规范，由输入事实标明是否参加或成为。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-membership-volunteers.json`](../../../data/semantic_coverage/red-cross-membership-volunteers.json)。
