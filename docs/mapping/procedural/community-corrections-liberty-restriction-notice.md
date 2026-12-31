## 《社区矫正法》第三十二条：限制人身自由情形的通知义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形的，有关机关应当及时通知社区矫正机构。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice`，命名空间 `CnLaw.Semantics.CommunityCorrections.LibertyRestrictionNotice`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（限制人身自由情形的通知） | 社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形 ∧ 有关机关及时通知社区矫正机构 → 第32条要求成立。 | `art32_liberty_restriction_notice_iff`, `art32_liberty_restriction_notice_negated_iff`, `art32_liberty_restriction_notice_edges` |

**未纳入本模块。** “被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形”“有关机关”“及时”的认定，均由外部规范或事实核定。

**适用说明。** 第32条为二要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-liberty-restriction-notice.json`](../../../data/semantic_coverage/community-corrections-liberty-restriction-notice.json)。
