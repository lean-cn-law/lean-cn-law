## 《社区矫正法》第二十八条：考核奖惩与考核结果的作用

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构根据社区矫正对象的表现，依照有关规定对其实施考核奖惩。社区矫正对象认罪悔罪、遵守法律法规、服从监督管理、接受教育表现突出的，应当给予表扬。社区矫正对象违反法律法规或者监督管理规定的，应当视情节依法给予训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行。对社区矫正对象的考核结果，可以作为认定其是否确有悔改表现或者是否严重违反监督管理规定的依据。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment`，命名空间 `CnLaw.Semantics.CommunityCorrections.AssessmentRewardPunishment`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第一款第一句（考核奖惩） | 根据社区矫正对象的表现 ∧ 依照有关规定对其实施考核奖惩 → 第28条第一款第一句要求成立。 | `art28_assessment_reward_iff`, `art28_assessment_reward_negated_iff`, `art28_assessment_reward_edges` |
| 第28条第一款第二句（表扬条件） | 认罪悔罪 ∧ 遵守法律法规 ∧ 服从监督管理 ∧ 接受教育表现突出 → 表扬条件成立。 | `art28_praise_iff`, `art28_praise_negated_iff`, `art28_praise_edges` |
| 第28条第一款第三句（违规处理） | 违反法律法规或者监督管理规定 ∧ 视情节依法给予训诫、警告、提请治安管理处罚或者提请撤销缓刑、撤销假释、收监执行 → 第28条第一款第三句要求成立。 | `art28_sanction_iff`, `art28_sanction_negated_iff`, `art28_sanction_edges` |
| 第28条第二款（考核结果作用） | 考核结果 ∧ 作为认定其是否确有悔改表现或者是否严重违反监督管理规定依据 → 第28条第二款要求成立。 | `art28_assessment_basis_iff`, `art28_assessment_basis_negated_iff`, `art28_assessment_basis_edges` |

**未纳入本模块。** “社区矫正对象的表现”“有关规定”“认罪悔罪”“表现突出”“视情节”“训诫、警告、提请公安机关予以治安管理处罚，或者依法提请撤销缓刑、撤销假释、对暂予监外执行的收监执行”“考核结果”的认定，均由外部规范或事实核定。

**适用说明。** 第28条四组规则均为合取结构（含四要件表扬条件）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-assessment-reward-punishment.json`](../../../data/semantic_coverage/community-corrections-assessment-reward-punishment.json)。
