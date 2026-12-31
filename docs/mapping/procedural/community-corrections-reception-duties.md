## 《社区矫正法》第二十二条：接收、核对与宣告义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties`，命名空间 `CnLaw.Semantics.CommunityCorrections.ReceptionDuties`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条（接收、核对与建档） | 依法接收社区矫正对象 ∧ 核对法律文书 ∧ 核实身份 ∧ 办理接收登记 ∧ 建立档案 ∧ 宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定 → 第22条接收建档义务成立。 | `art22_reception_duties_iff`, `art22_reception_duties_negated_iff`, `art22_reception_duties_edges` |
| 第22条（宣告内容） | 宣告犯罪事实 ∧ 宣告执行社区矫正的期限 ∧ 宣告应当遵守的规定 → 第22条宣告内容要求成立。 | `art22_announcement_content_iff`, `art22_announcement_content_negated_iff`, `art22_announcement_content_edges` |

**未纳入本模块。** “依法接收社区矫正对象”“法律文书”“身份”“接收登记”“档案”“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定，均由外部规范或事实核定。

**适用说明。** 第22条接收建档义务为六要件合取；宣告内容为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ReceptionDuties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-reception-duties.json`](../../../data/semantic_coverage/community-corrections-reception-duties.json)。
