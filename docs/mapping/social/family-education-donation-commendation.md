## 《家庭教育促进法》第十二条：捐赠志愿服务与表彰奖励

《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）第十二条：国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。

模块 `CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`，命名空间 `CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`。与既有 `FamilyEducation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条第1款 | 鼓励支持捐赠或志愿服务 ∧ 符合条件依法给予税收优惠 → 第12条第1款要求成立。 | `art12_donation_volunteer_iff`, `art12_donation_volunteer_negated_iff`, `art12_donation_volunteer_edges` |
| 第12条第2款 | 组织和个人做出突出贡献 ∧ 按照有关规定给予表彰奖励 → 第12条第2款要求成立。 | `art12_commendation_reward_iff`, `art12_commendation_reward_negated_iff`, `art12_commendation_reward_edges` |

**未纳入本模块。** 捐赠志愿服务、税收优惠条件、突出贡献与表彰奖励的具体认定，均由外部规范或事实核定。

**适用说明。** 第12条分两款核验，均为两要件合取。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_028/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/family-education-donation-commendation.json`](../../../data/semantic_coverage/family-education-donation-commendation.json)。
