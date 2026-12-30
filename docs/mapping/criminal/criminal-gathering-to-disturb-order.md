## 《刑法》第二百九十条：聚众扰乱社会秩序罪、聚众冲击国家机关罪等

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十条（四款）：第1款聚众扰乱社会秩序，情节严重，致使工作、生产、营业和教学、科研、医疗无法进行，造成严重损失的，对首要分子，处三年以上七年以下有期徒刑；对其他积极参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。第2款聚众冲击国家机关，致使国家机关工作无法进行，造成严重损失的，对首要分子，处五年以上十年以下有期徒刑；对其他积极参加的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。第3款多次扰乱国家机关工作秩序，经行政处罚后仍不改正，造成严重后果的，处三年以下有期徒刑、拘役或者管制。第4款多次组织、资助他人非法聚集，扰乱社会秩序，情节严重的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.GatheringToDisturbOrderCrime` · 命名空间 `CnLaw.Semantics.CriminalGatheringToDisturbOrder`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第290条第1款（构成要件） | 聚众扰乱社会秩序 ∧ 情节严重 ∧ 致使工作、生产、营业和教学、科研、医疗无法进行 ∧ 造成严重损失 → 构成要件成立（对首要分子与其他积极参加者为同一构成要件）。 | `art290_para1_elements_iff`, `art290_para1_elements_negated_iff`, `art290_para1_elements_edges` |
| 第290条第1款首要分子有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art290_para1_principal_fixed_term_bounds_iff`, `art290_para1_principal_fixed_term_bounds_negated_iff`, `art290_para1_principal_fixed_term_bounds_edges` |
| 第290条第1款其他积极参加者有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art290_para1_active_fixed_term_bounds_iff`, `art290_para1_active_fixed_term_bounds_negated_iff`, `art290_para1_active_fixed_term_bounds_edges` |
| 第290条第2款（构成要件） | 聚众冲击国家机关 ∧ 致使国家机关工作无法进行 ∧ 造成严重损失 → 构成要件成立（对首要分子与其他积极参加者为同一构成要件）。 | `art290_para2_elements_iff`, `art290_para2_elements_negated_iff`, `art290_para2_elements_edges` |
| 第290条第2款首要分子有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art290_para2_principal_fixed_term_bounds_iff`, `art290_para2_principal_fixed_term_bounds_negated_iff`, `art290_para2_principal_fixed_term_bounds_edges` |
| 第290条第2款其他积极参加者有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art290_para2_active_fixed_term_bounds_iff`, `art290_para2_active_fixed_term_bounds_negated_iff`, `art290_para2_active_fixed_term_bounds_edges` |
| 第290条第3款（构成要件） | 多次扰乱国家机关工作秩序 ∧ 经行政处罚后仍不改正 ∧ 造成严重后果 → 构成要件成立。 | `art290_para3_elements_iff`, `art290_para3_elements_negated_iff`, `art290_para3_elements_edges` |
| 第290条第3款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art290_para3_fixed_term_bounds_iff`, `art290_para3_fixed_term_bounds_negated_iff`, `art290_para3_fixed_term_bounds_edges` |
| 第290条第4款（构成要件） | 多次组织、资助他人非法聚集 ∧ 扰乱社会秩序 ∧ 情节严重 → 构成要件成立。 | `art290_para4_elements_iff`, `art290_para4_elements_negated_iff`, `art290_para4_elements_edges` |
| 第290条第4款有期徒刑幅度 | 依照前款（第3款）规定处罚，三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art290_para4_fixed_term_bounds_iff`, `art290_para4_fixed_term_bounds_negated_iff`, `art290_para4_fixed_term_bounds_edges` |

**未纳入本模块。** “首要分子”“其他积极参加的”“情节严重”“多次”“组织、资助”“非法聚集”“严重损失”“经行政处罚后仍不改正”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役、管制与剥夺政治权利的具体适用，均由外部规范或事实核定。

**适用说明。** 第290条四款分别建模：第1款与第2款按行为角色分别核验首要分子与其他积极参加者的有期徒刑幅度，构成要件相同；第3款与第4款（依前款处罚）处三年以下有期徒刑、拘役或者管制；有期徒刑月数依第45条与第99条核定（6–36、36–84、6–60、60–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GatheringToDisturbOrderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GatheringToDisturbOrderCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第290条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-gathering-to-disturb-order.json`](../../../data/semantic_coverage/criminal-gathering-to-disturb-order.json)。
