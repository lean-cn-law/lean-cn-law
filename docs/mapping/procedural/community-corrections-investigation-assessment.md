## 《社区矫正法》第十八条：调查评估与协助义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。居民委员会、村民委员会等组织应当提供必要的协助。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment`，命名空间 `CnLaw.Semantics.CommunityCorrections.InvestigationAssessment`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第一句（调查评估委托） | 根据需要 ∧ 委托社区矫正机构或者有关社会组织 ∧ 对被告人或者罪犯的社会危险性和对所居住社区的影响进行调查评估 → 调查评估委托要求成立。 | `art18_investigation_assessment_iff`, `art18_investigation_assessment_negated_iff`, `art18_investigation_assessment_edges` |
| 第18条第二句（协助义务） | 居民委员会、村民委员会等组织 → 应当提供必要的协助。 | `art18_assistance_obligation_iff`, `art18_assistance_obligation_negated_iff`, `art18_assistance_obligation_edges` |

**未纳入本模块。** “社区矫正决定机关”“社区矫正机构或者有关社会组织”“社会危险性和对所居住社区的影响”“必要的协助”的认定与调查评估的具体实施，均由外部规范或事实核定。

**适用说明。** 第18条第一句为三要件合取；第二句为单条件适用对象。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-investigation-assessment.json`](../../../data/semantic_coverage/community-corrections-investigation-assessment.json)。
