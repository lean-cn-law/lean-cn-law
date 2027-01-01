## 《黑土地保护法》第二十五条：社会资本、保险业务与合作社利益联结

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十五条分三款规定社会资本投入黑土地保护的三项原则与投资者权益保护、鼓励保险机构开展黑土地保护相关保险业务，以及支持合作社等与农户建立利益联结和社会化服务机制。

模块 `CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`，命名空间 `CnLaw.Semantics.BlackSoil.MarketAndSocialParticipation`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条第1款 | 三项原则 ∧ 鼓励社会资本投入 ∧ 保护投资者权益 五项全部成立 → 第1款要求成立。 | `art25_paragraph1_iff`, `art25_paragraph1_negated_iff`, `art25_paragraph1_edges` |
| 第25条第2款 | 鼓励保险机构开展保险业务 ∧ 业务与黑土地保护相关 → 第2款要求成立。 | `art25_paragraph2_iff`, `art25_paragraph2_negated_iff`, `art25_paragraph2_edges` |
| 第25条第3款 | 利益联结机制 ∧ 社会化服务机制 ∧ 适度规模经营 ∧ 品质品牌标准化生产 ∧ 提高产出效益 五项全部成立 → 第3款要求成立。 | `art25_paragraph3_iff`, `art25_paragraph3_negated_iff`, `art25_paragraph3_edges` |

**未纳入本模块。** 社会资本、保险业务、利益联结、社会化服务及规模经营的具体认定，由外部事实或有权解释核定；“农民专业合作社、企业等”为不穷尽列举；第2款鼓励性规范非强制投保。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-market-social-participation.json`](../../../data/semantic_coverage/black-soil-market-social-participation.json)。
