## 《社区矫正法》第十四条：社区矫正机构工作人员纪律要求

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构工作人员应当严格遵守宪法和法律，忠于职守，严守纪律，清正廉洁。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline`，命名空间 `CnLaw.Semantics.CommunityCorrections.StaffDiscipline`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条（工作人员纪律） | 严格遵守宪法和法律 ∧ 忠于职守 ∧ 严守纪律 ∧ 清正廉洁 → 第14条工作人员纪律要求成立。 | `art14_staff_discipline_iff`, `art14_staff_discipline_negated_iff`, `art14_staff_discipline_edges` |

**未纳入本模块。** “宪法和法律”“忠于职守”“严守纪律”“清正廉洁”的认定，均由外部规范或事实核定。

**适用说明。** 第14条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-staff-discipline.json`](../../../data/semantic_coverage/community-corrections-staff-discipline.json)。
