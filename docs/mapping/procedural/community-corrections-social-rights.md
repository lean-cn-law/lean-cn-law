## 《社区矫正法》第四十三条：社会救助、社会保险、法律援助与协助义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象可以按照国家有关规定申请社会救助、参加社会保险、获得法律援助，社区矫正机构应当给予必要的协助。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights`，命名空间 `CnLaw.Semantics.CommunityCorrections.SocialRights`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第43条（权利事项） | 按照国家有关规定 ∧ 申请社会救助 ∧ 参加社会保险 ∧ 获得法律援助 → 第43条权利事项组合成立。 | `art43_social_rights_iff`, `art43_social_rights_negated_iff`, `art43_social_rights_edges` |
| 第43条（机构协助） | 社区矫正对象申请社会救助、参加社会保险、获得法律援助 ∧ 社区矫正机构给予必要的协助 → 第43条机构协助义务成立。 | `art43_institution_assistance_iff`, `art43_institution_assistance_negated_iff`, `art43_institution_assistance_edges` |

**未纳入本模块。** “按照国家有关规定”“社会救助”“社会保险”“法律援助”“必要的协助”的认定，均由外部规范或事实核定。

**适用说明。** 第43条权利事项为四要件合取，机构协助为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第043条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-social-rights.json`](../../../data/semantic_coverage/community-corrections-social-rights.json)。
