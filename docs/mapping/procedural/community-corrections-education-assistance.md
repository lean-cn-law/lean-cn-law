## 《社区矫正法》第三十九条：监护人、家庭成员、所在单位或就读学校协助教育

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象的监护人、家庭成员，所在单位或者就读学校应当协助社区矫正机构做好对社区矫正对象的教育。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance`，命名空间 `CnLaw.Semantics.CommunityCorrections.EducationAssistance`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第39条（协助教育） | 社区矫正对象的监护人、家庭成员，所在单位或者就读学校 ∧ 协助社区矫正机构 ∧ 做好对社区矫正对象的教育 → 第39条要求成立。 | `art39_education_assistance_iff`, `art39_education_assistance_negated_iff`, `art39_education_assistance_edges` |

**未纳入本模块。** “监护人、家庭成员，所在单位或者就读学校”“协助”“对社区矫正对象的教育”的认定，均由外部规范或事实核定。

**适用说明。** 第39条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationAssistance.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第039条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-education-assistance.json`](../../../data/semantic_coverage/community-corrections-education-assistance.json)。
