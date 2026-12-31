## 《社区矫正法》第三十三条：减刑建议、法院裁定期限与送达抄送

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象符合刑法规定的减刑条件的，社区矫正机构应当向社区矫正执行地的中级以上人民法院提出减刑建议，并将减刑建议书抄送同级人民检察院。人民法院应当在收到社区矫正机构的减刑建议书后三十日内作出裁定，并将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure`，命名空间 `CnLaw.Semantics.CommunityCorrections.CommutationProcedure`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条第一款（减刑建议） | 符合刑法规定的减刑条件 ∧ 向社区矫正执行地的中级以上人民法院提出减刑建议 ∧ 将减刑建议书抄送同级人民检察院 → 第33条第一款要求成立。 | `art33_commutation_proposal_iff`, `art33_commutation_proposal_negated_iff`, `art33_commutation_proposal_edges` |
| 第33条第二款（三十日裁定期限） | 收到减刑建议书后经过日数 ≤ 30 → 期限要求成立（第99条以内包括本数）。 | `art33_rule_deadline_iff`, `art33_rule_deadline_negated_iff`, `art33_rule_deadline_edges` |
| 第33条第二款（送达与抄送） | 作出裁定 ∧ 将裁定书送达社区矫正机构 ∧ 同时抄送人民检察院、公安机关 → 第33条第二款送达抄送要求成立。 | `art33_ruling_service_iff`, `art33_ruling_service_negated_iff`, `art33_ruling_service_edges` |

**未纳入本模块。** “符合刑法规定的减刑条件”“社区矫正执行地的中级以上人民法院”“同级人民检察院”“收到……后”的认定，均由外部规范或事实核定。

**适用说明。** 第33条第一款为三要件合取；第二款含30日期限 Nat 模型（第99条以内包括本数，边界29/30/31）与送达抄送三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第033条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-commutation-procedure.json`](../../../data/semantic_coverage/community-corrections-commutation-procedure.json)。
