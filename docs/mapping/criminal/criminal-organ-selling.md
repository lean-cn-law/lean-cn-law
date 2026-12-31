## 《刑法》第二百三十四条之一：组织出卖人体器官罪及相关转致

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百三十四条之一：组织他人出卖人体器官的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。未经本人同意摘取其器官，或者摘取不满十八周岁的人的器官，或者强迫、欺骗他人捐献器官的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。违背本人生前意愿摘取其尸体器官，或者本人生前未表示同意，违反国家规定，违背其近亲属意愿摘取其尸体器官的，依照本法第三百零二条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime` · 命名空间 `CnLaw.Semantics.CriminalOrganSelling`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第234条之一第一款（两档法定刑） | 组织他人出卖人体器官 ∧ 情节未达严重 → 五年以下有期徒刑，并处罚金；情节严重 → 五年以上有期徒刑，并处罚金或者没收财产（没收财产不在本模型）；两档互斥。 | `art234_1_penalty_tiers_iff`, `art234_1_penalty_tiers_negated_iff`, `art234_1_penalty_tiers_exclusive`, `art234_1_penalty_tiers_edges` |
| 第234条之一第一款有期徒刑幅度 | 基本档 6–60 个月；加重档 60–180 个月（第45条十五年上限）。 | `art234_1_basic_fixed_term_bounds_iff`, `art234_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第234条之一第二款（转致） | 未经本人同意摘取其器官 ∨ 摘取不满十八周岁的人的器官 ∨ 强迫、欺骗他人捐献器官 → 依照第234条、第232条的规定定罪处罚。 | `art234_1_paragraph_two_referral_iff`, `art234_1_paragraph_two_referral_negated_iff`, `art234_1_paragraph_two_referral_edges` |
| 第234条之一第二款（年龄要件） | 摘取器官 ∧ 器官提供者年龄 < 18 周岁 → 属于“摘取不满十八周岁的人的器官”。 | `art234_1_minor_organ_removal_iff`, `art234_1_minor_organ_removal_negated_iff`, `art234_1_minor_organ_removal_edges` |
| 第234条之一第三款（转致） | 违背本人生前意愿摘取其尸体器官 ∨ （本人生前未表示同意 ∧ 违反国家规定 ∧ 违背其近亲属意愿）摘取其尸体器官 → 依照第302条的规定定罪处罚。 | `art234_1_paragraph_three_referral_iff`, `art234_1_paragraph_three_referral_negated_iff`, `art234_1_paragraph_three_referral_edges` |

**未纳入本模块。** “组织他人出卖人体器官”“情节严重”“未经本人同意”“强迫、欺骗”“生前意愿”“违反国家规定”“近亲属”的认定，第234条、第232条、第302条的构成要件与量刑，均由外部规范或事实核定。

**适用说明。** 第234条之一第一款构成要件与情节严重两档互斥；有期徒刑月数依第45条与第99条核定（6–60、60–180）；第二款三情形择一、第三款“违背本人生前意愿” 或 “未同意 ∧ 违反国家规定 ∧ 违背近亲属意愿” 转致第302条；“不满十八周岁”单列年龄数值模型。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第234条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organ-selling.json`](../../../data/semantic_coverage/criminal-organ-selling.json)。
