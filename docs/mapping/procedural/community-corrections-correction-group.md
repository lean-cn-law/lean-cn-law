## 《社区矫正法》第二十五条：矫正小组的确定、组成与女性成员要求

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当根据社区矫正对象的情况，为其确定矫正小组，负责落实相应的矫正方案。根据需要，矫正小组可以由司法所、居民委员会、村民委员会的人员，社区矫正对象的监护人、家庭成员，所在单位或者就读学校的人员以及社会工作者、志愿者等组成。社区矫正对象为女性的，矫正小组中应有女性成员。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup`，命名空间 `CnLaw.Semantics.CommunityCorrections.CorrectionGroup`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条第一款（确定矫正小组） | 根据社区矫正对象的情况 ∧ 为其确定矫正小组 ∧ 负责落实相应的矫正方案 → 第25条第一款要求成立。 | `art25_correction_group_iff`, `art25_correction_group_negated_iff`, `art25_correction_group_edges` |
| 第25条第二款第一句（组成资格） | 根据需要 ∧ 属于司法所、居民委员会、村民委员会的人员、监护人、家庭成员、所在单位或者就读学校的人员以及社会工作者、志愿者等 → 组成资格成立。 | `art25_group_composition_iff`, `art25_group_composition_negated_iff`, `art25_group_composition_edges` |
| 第25条第二款第二句（女性成员要求） | 社区矫正对象为女性 ∧ 矫正小组中有女性成员 → 第25条第二款第二句要求成立。 | `art25_female_member_requirement_iff`, `art25_female_member_requirement_negated_iff`, `art25_female_member_requirement_edges` |

**未纳入本模块。** “社区矫正对象的情况”“矫正小组”“根据需要”“组成人员范围”“女性成员”的认定，均由外部规范或事实核定。

**适用说明。** 第25条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-correction-group.json`](../../../data/semantic_coverage/community-corrections-correction-group.json)。
