## 《社区矫正法》第三十八条：居民委员会、村民委员会引导志愿者和社区群众开展教育帮扶

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：居民委员会、村民委员会可以引导志愿者和社区群众，利用社区资源，采取多种形式，对有特殊困难的社区矫正对象进行必要的教育帮扶。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport`，命名空间 `CnLaw.Semantics.CommunityCorrections.CommunitySupport`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第38条（引导志愿者和社区群众） | 居民委员会、村民委员会 ∧ 引导志愿者和社区群众 ∧ 利用社区资源 ∧ 采取多种形式 ∧ 对有特殊困难的社区矫正对象进行必要的教育帮扶 → 第38条要求成立。 | `art38_community_support_iff`, `art38_community_support_negated_iff`, `art38_community_support_edges` |

**未纳入本模块。** “志愿者和社区群众”“社区资源”“多种形式”“有特殊困难的社区矫正对象”“必要的教育帮扶”的认定，均由外部规范或事实核定。

**适用说明。** 第38条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第038条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-community-support.json`](../../../data/semantic_coverage/community-corrections-community-support.json)。
