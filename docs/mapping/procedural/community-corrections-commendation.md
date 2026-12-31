## 《社区矫正法》第七条：表彰、奖励

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：对在社区矫正工作中做出突出贡献的组织、个人，按照国家有关规定给予表彰、奖励。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.Commendation`，命名空间 `CnLaw.Semantics.CommunityCorrections.Commendation`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（表彰、奖励） | 在社区矫正工作中做出突出贡献 ∧ 组织、个人 ∧ 按照国家有关规定给予表彰、奖励 → 第7条要求成立。 | `art7_commendation_iff`, `art7_commendation_negated_iff`, `art7_commendation_edges` |

**未纳入本模块。** “做出突出贡献”“组织、个人”“按照国家有关规定”“表彰、奖励”的认定，均由外部规范或事实核定。

**适用说明。** 第7条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Commendation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Commendation.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-commendation.json`](../../../data/semantic_coverage/community-corrections-commendation.json)。
