## 《刑法》第三百七十一条：聚众冲击军事禁区罪、聚众扰乱军事管理区秩序罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十一条（两款）：第1款聚众冲击军事禁区，严重扰乱军事禁区秩序的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。第2款聚众扰乱军事管理区秩序，情节严重，致使军事管理区工作无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryZoneDisorderCrime` · 命名空间 `CnLaw.Semantics.CriminalMilitaryZoneDisorder`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第371条第1款（构成要件） | 聚众冲击军事禁区 ∧ 严重扰乱军事禁区秩序 → 构成要件成立（对首要分子与其他积极参加者为同一构成要件）。 | `art371_para1_elements_iff`, `art371_para1_elements_negated_iff`, `art371_para1_elements_edges` |
| 第371条第1款首要分子有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art371_para1_principal_fixed_term_bounds_iff`, `art371_para1_principal_fixed_term_bounds_negated_iff`, `art371_para1_principal_fixed_term_bounds_edges` |
| 第371条第1款其他积极参加者有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art371_para1_active_fixed_term_bounds_iff`, `art371_para1_active_fixed_term_bounds_negated_iff`, `art371_para1_active_fixed_term_bounds_edges` |
| 第371条第2款（构成要件） | 聚众扰乱军事管理区秩序 ∧ 情节严重 ∧ 致使军事管理区工作无法进行 ∧ 造成严重损失 → 构成要件成立（对首要分子与其他积极参加者为同一构成要件）。 | `art371_para2_elements_iff`, `art371_para2_elements_negated_iff`, `art371_para2_elements_edges` |
| 第371条第2款首要分子有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art371_para2_principal_fixed_term_bounds_iff`, `art371_para2_principal_fixed_term_bounds_negated_iff`, `art371_para2_principal_fixed_term_bounds_edges` |
| 第371条第2款其他积极参加者有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art371_para2_active_fixed_term_bounds_iff`, `art371_para2_active_fixed_term_bounds_negated_iff`, `art371_para2_active_fixed_term_bounds_edges` |

**未纳入本模块。** “军事禁区”“军事管理区”“首要分子”“其他积极参加的”“情节严重”“严重损失”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役、管制、剥夺政治权利的具体适用，均由外部规范或事实核定。

**适用说明。** 第371条两款分别建模：第1款按行为角色分别核验首要分子（60–120）与其他积极参加者（6–60）的有期徒刑幅度；第2款首要分子（36–84）与其他积极参加者（6–36）；构成要件对两类角色相同；有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryZoneDisorderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryZoneDisorderCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第371条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-military-zone-disorder.json`](../../../data/semantic_coverage/criminal-military-zone-disorder.json)。
