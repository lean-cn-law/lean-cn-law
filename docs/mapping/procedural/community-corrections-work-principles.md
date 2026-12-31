## 《社区矫正法》第三条：社区矫正工作原则与目标

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正工作坚持监督管理与教育帮扶相结合，专门机关与社会力量相结合，采取分类管理、个别化矫正，有针对性地消除社区矫正对象可能重新犯罪的因素，帮助其成为守法公民。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples`，命名空间 `CnLaw.Semantics.CommunityCorrections.WorkPrinciples`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（工作原则与目标） | 监督管理与教育帮扶相结合 ∧ 专门机关与社会力量相结合 ∧ 采取分类管理、个别化矫正 ∧ 有针对性地消除社区矫正对象可能重新犯罪的因素 ∧ 帮助其成为守法公民 → 第3条工作原则与目标要求成立。 | `art3_work_principles_iff`, `art3_work_principles_negated_iff`, `art3_work_principles_edges` |

**未纳入本模块。** “监督管理与教育帮扶”“专门机关与社会力量”“分类管理、个别化矫正”“可能重新犯罪的因素”“守法公民”的认定与具体实施，均由外部规范或事实核定。

**适用说明。** 第3条工作原则与目标为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-work-principles.json`](../../../data/semantic_coverage/community-corrections-work-principles.json)。
