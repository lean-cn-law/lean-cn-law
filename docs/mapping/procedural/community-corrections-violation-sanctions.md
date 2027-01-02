## 《社区矫正法》第五十九条：违反监督管理规定的处罚与撤销缓刑、假释、收监处理

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象在社区矫正期间有违反监督管理规定行为的，由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚；具有撤销缓刑、假释或者暂予监外执行收监情形的，应当依法作出处理。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions`，命名空间 `CnLaw.Semantics.CommunityCorrections.ViolationSanctions`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第59条第一句（治安处罚） | 在社区矫正期间有违反监督管理规定行为 ∧ 由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚 → 第59条第一句要求成立。 | `art59_public_security_penalty_iff`, `art59_public_security_penalty_negated_iff`, `art59_public_security_penalty_edges` |
| 第59条第二句（撤销缓刑、假释、收监） | 具有撤销缓刑、假释或者暂予监外执行收监情形 ∧ 依法作出处理 → 第59条第二句要求成立。 | `art59_revocation_or_reincarceration_iff`, `art59_revocation_or_reincarceration_negated_iff`, `art59_revocation_or_reincarceration_edges` |

**未纳入本模块。** “违反监督管理规定行为”“《中华人民共和国治安管理处罚法》的规定”“撤销缓刑、假释或者暂予监外执行收监情形”“依法作出处理”的认定，均由外部规范或事实核定。

**适用说明。** 第59条两句均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第059条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-violation-sanctions.json`](../../../data/semantic_coverage/community-corrections-violation-sanctions.json)。
