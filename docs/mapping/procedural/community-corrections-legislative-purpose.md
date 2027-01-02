## 《社区矫正法》第一条：立法目的

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：为了推进和规范社区矫正工作，保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，提高教育矫正质量，促进社区矫正对象顺利融入社会，预防和减少犯罪，根据宪法，制定本法。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose`，命名空间 `CnLaw.Semantics.CommunityCorrections.LegislativePurpose`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 推进和规范社区矫正工作 ∧ 保障刑事判决、刑事裁定和暂予监外执行决定的正确执行 ∧ 提高教育矫正质量 ∧ 促进社区矫正对象顺利融入社会 ∧ 预防和减少犯罪 → 第1条立法目的组合成立。 | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**未纳入本模块。** “推进和规范社区矫正工作”“刑事判决、刑事裁定和暂予监外执行决定的正确执行”“教育矫正质量”“顺利融入社会”“预防和减少犯罪”的认定，均由外部规范或事实核定。

**适用说明。** 第1条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-legislative-purpose.json`](../../../data/semantic_coverage/community-corrections-legislative-purpose.json)。
