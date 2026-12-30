## 《刑法》第二百九十一条：聚众扰乱公共场所秩序、交通秩序罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十一条：聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序，聚众堵塞交通或者破坏交通秩序，抗拒、阻碍国家治安管理工作人员依法执行职务，情节严重的，对首要分子，处五年以下有期徒刑、拘役或者管制。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime` · 命名空间 `CnLaw.Semantics.CriminalPublicPlaceTrafficDisorder`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第291条（构成要件） | （聚众扰乱公共场所秩序 ∨ 聚众堵塞交通或者破坏交通秩序） ∧ 抗拒、阻碍国家治安管理工作人员依法执行职务 ∧ 情节严重 → 构成要件成立。 | `art291_elements_iff`, `art291_elements_negated_iff`, `art291_elements_edges` |
| 第291条（处罚对象） | 构成要件成立 ∧ 系首要分子 → 属本条处罚对象；构成要件不成立或者不是首要分子的，不属本条处罚对象。 | `art291_principal_only_iff`, `art291_principal_only_negated_iff`, `art291_principal_only_edges` |
| 第291条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art291_fixed_term_bounds_iff`, `art291_fixed_term_bounds_negated_iff`, `art291_fixed_term_bounds_edges` |

**未纳入本模块。** “公共场所秩序”“堵塞交通或者破坏交通秩序”“国家治安管理工作人员”“依法执行职务”“情节严重”“首要分子”的认定，自首立功、数罪并罚与宣告刑裁量，以及非首要分子是否受其他规范评价，均由外部规范或事实核定。

**适用说明。** 第291条仅对首要分子处刑。本模型允许两类聚众行为中的任一类或两类同时成立，另须满足抗拒、阻碍依法执行职务和情节严重两个条件。有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（架构结果见对应提交的 CI）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean --check-downstream`（生成 35 个候选，本地按默认上限选取 24 个，全部有效且均被拦截）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第291条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-public-place-traffic-disorder.json`](../../../data/semantic_coverage/criminal-public-place-traffic-disorder.json)。
