## 《社区矫正法》第三十四条：合法权益保障与申诉、控告、检举

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：开展社区矫正工作，应当保障社区矫正对象的合法权益。社区矫正的措施和方法应当避免对社区矫正对象的正常工作和生活造成不必要的影响；非依法律规定，不得限制或者变相限制社区矫正对象的人身自由。社区矫正对象认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举。受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy`，命名空间 `CnLaw.Semantics.CommunityCorrections.RightsRemedy`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第34条第一款（权益保障） | 保障合法权益 ∧ 避免对正常工作和生活造成不必要的影响 ∧ 非依法律规定不得限制或者变相限制人身自由 → 第34条第一款要求成立。 | `art34_rights_protection_iff`, `art34_rights_protection_negated_iff`, `art34_rights_protection_edges` |
| 第34条第二款（申诉权） | 认为合法权益受到侵害 ∧ 向人民检察院或者有关机关申诉、控告和检举 → 第34条第二款申诉权成立。 | `art34_complaint_right_iff`, `art34_complaint_right_negated_iff`, `art34_complaint_right_edges` |
| 第34条第二款（办理告知） | 受理机关及时办理 ∧ 将办理结果告知申诉人、控告人和检举人 → 第34条第二款办理告知义务成立。 | `art34_handling_and_notice_iff`, `art34_handling_and_notice_negated_iff`, `art34_handling_and_notice_edges` |

**未纳入本模块。** “合法权益”“不必要的”“非依法律规定”“变相限制人身自由”“认为其合法权益受到侵害”“及时办理”的认定，均由外部规范或事实核定。

**适用说明。** 第34条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsRemedy.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第034条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-rights-remedy.json`](../../../data/semantic_coverage/community-corrections-rights-remedy.json)。
