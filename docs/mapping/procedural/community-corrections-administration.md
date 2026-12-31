## 《社区矫正法》第八条：主管部门、有关部门与社区矫正委员会

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：国务院司法行政部门主管全国的社区矫正工作。县级以上地方人民政府司法行政部门主管本行政区域内的社区矫正工作。人民法院、人民检察院、公安机关和其他有关部门依照各自职责，依法做好社区矫正工作。人民检察院依法对社区矫正工作实行法律监督。地方人民政府根据需要设立社区矫正委员会，负责统筹协调和指导本行政区域内的社区矫正工作。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.Administration`，命名空间 `CnLaw.Semantics.CommunityCorrections.Administration`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条第一款（司法行政部门主管） | 国务院司法行政部门 ∨ 县级以上地方人民政府司法行政部门 → 属于主管范围。 | `art8_justice_administration_iff`, `art8_justice_administration_negated_iff`, `art8_justice_administration_edges` |
| 第8条第二款第一句（有关部门职责） | 人民法院、人民检察院、公安机关和其他有关部门 ∧ 依照各自职责依法做好社区矫正工作 → 职责要求成立。 | `art8_related_department_duties_iff`, `art8_related_department_duties_negated_iff`, `art8_related_department_duties_edges` |
| 第8条第二款第二句（法律监督） | 人民检察院 ∧ 依法对社区矫正工作实行法律监督 → 法律监督要求成立。 | `art8_procuratorate_supervision_iff`, `art8_procuratorate_supervision_negated_iff`, `art8_procuratorate_supervision_edges` |
| 第8条第三款（社区矫正委员会） | 地方人民政府根据需要 ∧ 设立社区矫正委员会 ∧ 负责统筹协调和指导本行政区域内的社区矫正工作 → 要求成立。 | `art8_community_correction_committee_iff`, `art8_community_correction_committee_negated_iff`, `art8_community_correction_committee_edges` |

**未纳入本模块。** “国务院司法行政部门”“县级以上地方人民政府司法行政部门”“各自职责”“法律监督”“根据需要”“统筹协调和指导”的认定，均由外部规范或事实核定。

**适用说明。** 第8条四组规则分别刻画司法行政部门主管范围（择一）、有关部门职责（二要件合取）、检察院法律监督（二要件合取）、社区矫正委员会（三要件合取）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Administration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Administration.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-administration.json`](../../../data/semantic_coverage/community-corrections-administration.json)。
