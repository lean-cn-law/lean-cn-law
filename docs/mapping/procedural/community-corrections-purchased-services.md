## 《社区矫正法》第四十条：购买社会工作服务、项目委托与跨地区帮扶交流

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构可以通过公开择优购买社区矫正社会工作服务或者其他社会服务，为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。社区矫正机构也可以通过项目委托社会组织等方式开展上述帮扶活动。国家鼓励有经验和资源的社会组织跨地区开展帮扶交流和示范活动。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices`，命名空间 `CnLaw.Semantics.CommunityCorrections.PurchasedServices`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第40条第一款（购买服务） | 通过公开择优购买社区矫正社会工作服务或者其他社会服务 ∧ 在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶 → 第40条第一款要求成立。 | `art40_purchasing_services_iff`, `art40_purchasing_services_negated_iff`, `art40_purchasing_services_edges` |
| 第40条第二款第一句（项目委托） | 通过项目委托社会组织等方式 ∧ 开展帮扶活动 → 第40条第二款第一句要求成立。 | `art40_project_entrustment_iff`, `art40_project_entrustment_negated_iff`, `art40_project_entrustment_edges` |
| 第40条第二款第二句（跨地区交流） | 国家鼓励有经验和资源的社会组织 ∧ 跨地区开展帮扶交流和示范活动 → 第40条第二款第二句要求成立。 | `art40_cross_regional_exchange_iff`, `art40_cross_regional_exchange_negated_iff`, `art40_cross_regional_exchange_edges` |

**未纳入本模块。** “公开择优购买”“社区矫正社会工作服务或者其他社会服务”“教育、心理辅导、职业技能培训、社会关系改善等方面”“项目委托社会组织等方式”“有经验和资源的社会组织”“跨地区”的认定，均由外部规范或事实核定。

**适用说明。** 第40条三组规则均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第040条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-purchased-services.json`](../../../data/semantic_coverage/community-corrections-purchased-services.json)。
