## 《刑法》第九十一条：公共财产的范围

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十一条：本法所称公共财产，是指下列财产：（一）国有财产；（二）劳动群众集体所有的财产；（三）用于扶贫和其他公益事业的社会捐助或者专项基金的财产。在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中的私人财产，以公共财产论。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalPublicPropertyDefinition`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第91条第一款（公共财产范围） | 国有财产 ∨ 劳动群众集体所有的财产 ∨ 用于扶贫和其他公益事业的社会捐助或者专项基金的财产 → 属于公共财产。 | `art91_public_property_iff`, `art91_public_property_negated_iff`, `art91_public_property_edges` |
| 第91条第二款（以公共财产论） | 私人财产 ∧ 在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中 → 以公共财产论。 | `art91_deemed_public_property_iff`, `art91_deemed_public_property_negated_iff`, `art91_deemed_public_property_edges` |

**未纳入本模块。** “国有财产”“劳动群众集体所有的财产”“用于扶贫和其他公益事业的社会捐助或者专项基金”“管理、使用或者运输中”的认定，具体财产归属的事实判断，第92条私人财产范围，均由外部规范或事实核定。

**适用说明。** 第91条第一款公共财产为三类择一（or）；第二款“以公共财产论”为“私人财产 ∧ 管理、使用或者运输中”二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第091条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-public-property-definition.json`](../../../data/semantic_coverage/criminal-public-property-definition.json)。
