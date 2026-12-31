## 《社区矫正法》第五十六条：群团组织协助与其他社会组织参与

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：共产主义青年团、妇女联合会、未成年人保护组织应当依法协助社区矫正机构做好未成年人社区矫正工作。国家鼓励其他未成年人相关社会组织参与未成年人社区矫正工作，依法给予政策支持。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations`，命名空间 `CnLaw.Semantics.CommunityCorrections.MinorOrganizations`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第56条第一款（群团组织协助） | 共产主义青年团、妇女联合会、未成年人保护组织 ∧ 依法协助社区矫正机构 ∧ 做好未成年人社区矫正工作 → 第56条第一款要求成立。 | `art56_organizations_assistance_iff`, `art56_organizations_assistance_negated_iff`, `art56_organizations_assistance_edges` |
| 第56条第二款（社会组织参与） | 国家鼓励其他未成年人相关社会组织 ∧ 参与未成年人社区矫正工作 ∧ 依法给予政策支持 → 第56条第二款要求成立。 | `art56_social_organizations_participation_iff`, `art56_social_organizations_participation_negated_iff`, `art56_social_organizations_participation_edges` |

**未纳入本模块。** “共产主义青年团、妇女联合会、未成年人保护组织”“未成年人相关社会组织”“政策支持”的认定，均由外部规范或事实核定。

**适用说明。** 第56条两款均为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第056条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-minor-organizations.json`](../../../data/semantic_coverage/community-corrections-minor-organizations.json)。
