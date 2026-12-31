## 《社区矫正法》第十三条：鼓励、支持社会力量参与

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：国家鼓励、支持企业事业单位、社会组织、志愿者等社会力量依法参与社区矫正工作。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces`，命名空间 `CnLaw.Semantics.CommunityCorrections.SocialForces`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（鼓励、支持社会力量参与） | 国家鼓励、支持 ∧ 企业事业单位、社会组织、志愿者等社会力量 ∧ 依法参与社区矫正工作 → 第13条要求成立。 | `art13_social_forces_participation_iff`, `art13_social_forces_participation_negated_iff`, `art13_social_forces_participation_edges` |

**未纳入本模块。** “企业事业单位、社会组织、志愿者等社会力量”“依法参与社区矫正工作”的认定，均由外部规范或事实核定。

**适用说明。** 第13条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-social-forces.json`](../../../data/semantic_coverage/community-corrections-social-forces.json)。
