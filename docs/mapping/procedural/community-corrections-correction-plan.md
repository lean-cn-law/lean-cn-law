## 《社区矫正法》第二十四条：针对性矫正方案与分类管理、个别化矫正

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正。矫正方案应当根据社区矫正对象的表现等情况相应调整。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan`，命名空间 `CnLaw.Semantics.CommunityCorrections.CorrectionPlan`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条第一句（针对性矫正方案） | 根据裁判内容和社区矫正对象等情况 ∧ 制定有针对性的矫正方案 ∧ 实现分类管理、个别化矫正 → 第24条第一句要求成立。 | `art24_correction_plan_iff`, `art24_correction_plan_negated_iff`, `art24_correction_plan_edges` |
| 第24条第二句（方案调整） | 根据社区矫正对象的表现等情况 ∧ 相应调整矫正方案 → 第24条第二句要求成立。 | `art24_plan_adjustment_iff`, `art24_plan_adjustment_negated_iff`, `art24_plan_adjustment_edges` |

**未纳入本模块。** “裁判内容和……等情况”“有针对性的矫正方案”“分类管理、个别化矫正”“社区矫正对象的表现等情况”的认定，均由外部规范或事实核定。

**适用说明。** 第24条第一句为三要件合取，第二句为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionPlan.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-correction-plan.json`](../../../data/semantic_coverage/community-corrections-correction-plan.json)。
