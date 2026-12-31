## 《社区矫正法》第三十六条：法治道德教育与因人施教

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构根据需要，对社区矫正对象进行法治、道德等教育，增强其法治观念，提高其道德素质和悔罪意识。对社区矫正对象的教育应当根据其个体特征、日常表现等实际情况，充分考虑其工作和生活情况，因人施教。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent`，命名空间 `CnLaw.Semantics.CommunityCorrections.EducationContent`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条第一款（教育内容与目标） | 根据需要 ∧ 进行法治、道德等教育 ∧ 增强法治观念 ∧ 提高道德素质和悔罪意识 → 第36条第一款要求成立。 | `art36_education_content_iff`, `art36_education_content_negated_iff`, `art36_education_content_edges` |
| 第36条第二款（因人施教） | 根据个体特征、日常表现等实际情况 ∧ 充分考虑工作和生活情况 ∧ 因人施教 → 第36条第二款要求成立。 | `art36_individualized_education_iff`, `art36_individualized_education_negated_iff`, `art36_individualized_education_edges` |

**未纳入本模块。** “根据需要”“法治、道德等教育”“法治观念”“道德素质和悔罪意识”“个体特征、日常表现等实际情况”“因人施教”的认定，均由外部规范或事实核定。

**适用说明。** 第36条第一款为四要件合取；第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-education-content.json`](../../../data/semantic_coverage/community-corrections-education-content.json)。
