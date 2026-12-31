## 《家庭教育促进法》第十条：公益性家庭教育服务活动

《中华人民共和国家庭教育促进法》（cn_06_028，2021-10-23 通过，2022-01-01 施行）第十条：国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。

模块 `CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`，命名空间 `CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`。与既有 `FamilyEducation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第10条（公益性服务） | 企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动 ∧ 国家鼓励和支持 → 第10条要求成立。 | `art10_public_welfare_services_iff`, `art10_public_welfare_services_negated_iff`, `art10_public_welfare_services_edges` |

**未纳入本模块。** 主体范围、公益性活动与国家鼓励支持的具体认定，均由外部规范或事实核定。

**适用说明。** 第10条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_028/articles/第010条.md`；全国覆盖登记见 [`data/semantic_coverage/family-education-public-welfare.json`](../../../data/semantic_coverage/family-education-public-welfare.json)。
