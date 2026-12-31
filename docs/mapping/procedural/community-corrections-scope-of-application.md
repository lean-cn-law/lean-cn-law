## 《社区矫正法》第二条：社区矫正的适用对象与本法适用范围

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：对被判处管制、宣告缓刑、假释和暂予监外执行的罪犯，依法实行社区矫正。对社区矫正对象的监督管理、教育帮扶等活动，适用本法。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication`，命名空间 `CnLaw.Semantics.CommunityCorrections.ScopeOfApplication`。与既有 `CommunityCorrections/Execution`、`RevocationReview` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第一款（四类社区矫正对象） | 被判处管制 ∨ 宣告缓刑 ∨ 假释 ∨ 暂予监外执行的罪犯 → 依法实行社区矫正。 | `art2_community_correction_applicability_iff`, `art2_community_correction_applicability_negated_iff`, `art2_community_correction_applicability_edges` |
| 第2条第二款（本法适用范围） | 社区矫正对象 ∧ 监督管理、教育帮扶等活动 → 适用本法。 | `art2_scope_of_law_iff`, `art2_scope_of_law_negated_iff`, `art2_scope_of_law_edges` |

**未纳入本模块。** “被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”“社区矫正对象”“监督管理、教育帮扶等活动”的认定与具体实施，均由外部规范或事实核定。

**适用说明。** 第2条第一款四类对象为择一（“或者”）；第二款为二要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-scope-of-application.json`](../../../data/semantic_coverage/community-corrections-scope-of-application.json)。
