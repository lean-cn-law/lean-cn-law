## 《社区矫正法》第六条：社区矫正经费保障

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：各级人民政府应当将社区矫正经费列入本级政府预算。居民委员会、村民委员会和其他社会组织依法协助社区矫正机构开展工作所需的经费应当按照规定列入社区矫正机构本级政府预算。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.Funding`，命名空间 `CnLaw.Semantics.CommunityCorrections.Funding`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第6条第一款（本级政府预算） | 各级人民政府 ∧ 将社区矫正经费列入本级政府预算 → 第6条第一款要求成立。 | `art6_budget_inclusion_iff`, `art6_budget_inclusion_negated_iff`, `art6_budget_inclusion_edges` |
| 第6条第二款（协助经费） | 居民委员会、村民委员会和其他社会组织 ∧ 依法协助社区矫正机构开展工作 ∧ 所需经费按照规定列入社区矫正机构本级政府预算 → 第6条第二款要求成立。 | `art6_assistance_funding_iff`, `art6_assistance_funding_negated_iff`, `art6_assistance_funding_edges` |

**未纳入本模块。** “各级人民政府”“社区矫正经费”“本级政府预算”“依法协助社区矫正机构开展工作”“按照规定”的认定，均由外部规范或事实核定。

**适用说明。** 第6条第一款为二要件合取；第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Funding`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Funding.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第006条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-funding.json`](../../../data/semantic_coverage/community-corrections-funding.json)。
