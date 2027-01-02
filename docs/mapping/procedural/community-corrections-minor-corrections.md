## 《社区矫正法》第五十二条：未成年社区矫正对象的针对性矫正措施

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，采取针对性的矫正措施。社区矫正机构为未成年社区矫正对象确定矫正小组，应当吸收熟悉未成年人身心特点的人员参加。对未成年人的社区矫正，应当与成年人分别进行。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections`，命名空间 `CnLaw.Semantics.CommunityCorrections.MinorCorrections`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第52条第一款（针对性措施） | 根据未成年社区矫正对象相关情况 ∧ 采取针对性的矫正措施 → 第52条第一款要求成立。 | `art52_targeted_measures_iff`, `art52_targeted_measures_negated_iff`, `art52_targeted_measures_edges` |
| 第52条第二款（矫正小组） | 为未成年社区矫正对象确定矫正小组 ∧ 吸收熟悉未成年人身心特点的人员参加 → 第52条第二款要求成立。 | `art52_correction_group_members_iff`, `art52_correction_group_members_negated_iff`, `art52_correction_group_members_edges` |
| 第52条第三款（分别进行） | 对未成年人的社区矫正 ∧ 与成年人分别进行 → 第52条第三款要求成立。 | `art52_separate_conduct_iff`, `art52_separate_conduct_negated_iff`, `art52_separate_conduct_edges` |

**未纳入本模块。** “未成年社区矫正对象”“相关情况”“针对性的矫正措施”“熟悉未成年人身心特点的人员”“分别进行”的认定，均由外部规范或事实核定。

**适用说明。** 第52条三款均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第052条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-minor-corrections.json`](../../../data/semantic_coverage/community-corrections-minor-corrections.json)。
