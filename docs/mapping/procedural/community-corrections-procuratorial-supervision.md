## 《社区矫正法》第六十二条：人民检察院的纠正意见、检察建议与书面回复

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：人民检察院发现社区矫正工作违反法律规定的，应当依法提出纠正意见、检察建议。有关单位应当将采纳纠正意见、检察建议的情况书面回复人民检察院，没有采纳的应当说明理由。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision`，命名空间 `CnLaw.Semantics.CommunityCorrections.ProcuratorialSupervision`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第62条第一句（检察监督） | 人民检察院发现社区矫正工作违反法律规定 ∧ 依法提出纠正意见、检察建议 → 第62条第一句要求成立。 | `art62_procuratorate_supervision_iff`, `art62_procuratorate_supervision_negated_iff`, `art62_procuratorate_supervision_edges` |
| 第62条第二句（书面回复） | 有关单位收到纠正意见、检察建议 ∧ 将采纳情况书面回复人民检察院 ∧ 没有采纳的说明理由 → 第62条第二句要求成立。 | `art62_written_reply_iff`, `art62_written_reply_negated_iff`, `art62_written_reply_edges` |

**未纳入本模块。** “社区矫正工作违反法律规定”“纠正意见、检察建议”“采纳情况”“书面回复”“说明理由”的认定，均由外部规范或事实核定。

**适用说明。** 第62条第一句为二要件合取，第二句为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第062条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-procuratorial-supervision.json`](../../../data/semantic_coverage/community-corrections-procuratorial-supervision.json)。
