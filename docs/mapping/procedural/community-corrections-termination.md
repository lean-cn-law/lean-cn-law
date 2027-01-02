## 《社区矫正法》第四十五条：社区矫正的终止

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象被裁定撤销缓刑、假释，被决定收监执行，或者社区矫正对象死亡的，社区矫正终止。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.Termination`，命名空间 `CnLaw.Semantics.CommunityCorrections.Termination`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第45条（社区矫正终止） | 被裁定撤销缓刑、假释 ∨ 被决定收监执行 ∨ 社区矫正对象死亡 → 第45条社区矫正终止事由成立。 | `art45_termination_iff`, `art45_termination_negated_iff`, `art45_termination_edges` |

**未纳入本模块。** “撤销缓刑、假释”“收监执行”“死亡”的认定，均由外部规范或事实核定。

**适用说明。** 第45条为三类终止事由择一。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Termination`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Termination.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第045条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-termination.json`](../../../data/semantic_coverage/community-corrections-termination.json)。
