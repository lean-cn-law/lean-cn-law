## 《社区矫正法》第三十一条：对正在实施的违法行为的制止与通知公安机关

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为的，应当立即制止；制止无效的，应当立即通知公安机关到场处置。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify`，命名空间 `CnLaw.Semantics.CommunityCorrections.StopAndNotify`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第31条第一句（立即制止） | 发现正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为 ∧ 立即制止 → 第31条第一句要求成立。 | `art31_stop_violation_iff`, `art31_stop_violation_negated_iff`, `art31_stop_violation_edges` |
| 第31条第二句（通知公安机关） | 制止无效 ∧ 立即通知公安机关到场处置 → 第31条第二句要求成立。 | `art31_notify_police_iff`, `art31_notify_police_negated_iff`, `art31_notify_police_edges` |

**未纳入本模块。** “违反监督管理规定的行为”“违反人民法院禁止令等违法行为”“立即制止”“制止无效”“到场处置”的认定，均由外部规范或事实核定。

**适用说明。** 第31条两句均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第031条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-stop-and-notify.json`](../../../data/semantic_coverage/community-corrections-stop-and-notify.json)。
