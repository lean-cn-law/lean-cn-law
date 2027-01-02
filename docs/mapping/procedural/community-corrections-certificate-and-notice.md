## 《社区矫正法》第四十四条：解除社区矫正证明书与通知

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象矫正期满或者被赦免的，社区矫正机构应当向社区矫正对象发放解除社区矫正证明书，并通知社区矫正决定机关、所在地的人民检察院、公安机关。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice`，命名空间 `CnLaw.Semantics.CommunityCorrections.CertificateAndNotice`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第44条（发放解除社区矫正证明书） | 矫正期满或者被赦免 ∧ 发放解除社区矫正证明书 → 第44条发放证明要求成立。 | `art44_certificate_issuance_iff`, `art44_certificate_issuance_negated_iff`, `art44_certificate_issuance_edges` |
| 第44条（通知决定机关、检察院、公安机关） | 矫正期满或者被赦免 ∧ 通知社区矫正决定机关、所在地的人民检察院、公安机关 → 第44条通知要求成立。 | `art44_release_notification_iff`, `art44_release_notification_negated_iff`, `art44_release_notification_edges` |

**未纳入本模块。** “矫正期满或者被赦免”“解除社区矫正证明书”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定，均由外部规范或事实核定。

**适用说明。** 第44条两组规则均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第044条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-certificate-and-notice.json`](../../../data/semantic_coverage/community-corrections-certificate-and-notice.json)。
