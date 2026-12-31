## 《社区矫正法》第十条：社区矫正机构工作人员的配备与职责

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当配备具有法律等专业知识的专门国家工作人员（以下称社区矫正机构工作人员），履行监督管理、教育帮扶等执法职责。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping`，命名空间 `CnLaw.Semantics.CommunityCorrections.StaffEquipping`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条（专门国家工作人员配备） | 配备专门国家工作人员 ∧ 具有法律等专业知识 → 第10条配备要求成立。 | `art10_staff_equipping_iff`, `art10_staff_equipping_negated_iff`, `art10_staff_equipping_edges` |
| 第10条（监督管理、教育帮扶等执法职责） | 履行监督管理职责 ∧ 履行教育帮扶职责 ∧ 履行执法职责 → 第10条职责要求成立。 | `art10_staff_duties_iff`, `art10_staff_duties_negated_iff`, `art10_staff_duties_edges` |

**未纳入本模块。** “专门国家工作人员”“法律等专业知识”“监督管理、教育帮扶等执法职责”的认定，均由外部规范或事实核定。

**适用说明。** 第10条配备要求为二要件合取，职责要求为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-staff-equipping.json`](../../../data/semantic_coverage/community-corrections-staff-equipping.json)。
