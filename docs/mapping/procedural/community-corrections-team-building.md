## 《社区矫正法》第十六条：社区矫正工作队伍建设

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：国家推进高素质的社区矫正工作队伍建设。社区矫正机构应当加强对社区矫正工作人员的管理、监督、培训和职业保障，不断提高社区矫正工作的规范化、专业化水平。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding`，命名空间 `CnLaw.Semantics.CommunityCorrections.TeamBuilding`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条第一句（队伍建设） | 国家推进 ∧ 高素质 ∧ 社区矫正工作队伍建设 → 第16条第一句要求成立。 | `art16_team_building_iff`, `art16_team_building_negated_iff`, `art16_team_building_edges` |
| 第16条第二句（管理、监督、培训、职业保障与水平提升） | 加强管理 ∧ 监督 ∧ 培训 ∧ 职业保障 ∧ 不断提高规范化、专业化水平 → 第16条第二句要求成立。 | `art16_staff_development_iff`, `art16_staff_development_negated_iff`, `art16_staff_development_edges` |

**未纳入本模块。** “高素质”“社区矫正工作队伍建设”“管理、监督、培训、职业保障”“规范化、专业化水平”的认定，均由外部规范或事实核定。

**适用说明。** 第16条第一句为三要件合取；第二句为五要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-team-building.json`](../../../data/semantic_coverage/community-corrections-team-building.json)。
