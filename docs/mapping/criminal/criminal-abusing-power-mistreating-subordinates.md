## 《刑法》第四百四十三条：虐待部属罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十三条：滥用职权，虐待部属，情节恶劣，致人重伤或者造成其他严重后果的，处五年以下有期徒刑或者拘役；致人死亡的，处五年以上有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerMistreatingSubordinatesCrime` · 命名空间 `CnLaw.Semantics.CriminalAbusingPowerMistreatingSubordinates`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第443条（构成要件） | 滥用职权，虐待部属 ∧ 情节恶劣 ∧ （致人重伤 ∨ 造成其他严重后果） → 构成要件成立。 | `art443_elements_iff`, `art443_elements_negated_iff`, `art443_elements_edges` |
| 第443条（两档法定刑） | 构成要件成立 ∧ 未致人死亡 → 基本档（五年以下有期徒刑或者拘役）；构成要件成立 ∧ 致人死亡 → 加重档（五年以上有期徒刑）；两档互斥。 | `art443_penalty_tiers_iff`, `art443_penalty_tiers_negated_iff`, `art443_penalty_tiers_exclusive`, `art443_penalty_tiers_edges` |
| 第443条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art443_basic_fixed_term_bounds_iff`, `art443_basic_fixed_term_bounds_negated_iff`, `art443_basic_fixed_term_bounds_edges` |
| 第443条加重档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月（第99条“以上”包括本数）。 | `art443_aggravated_fixed_term_bounds_iff`, `art443_aggravated_fixed_term_bounds_negated_iff`, `art443_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “滥用职权”“虐待部属”“情节恶劣”“重伤”“其他严重后果”“死亡”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第443条构成要件为“滥用职权，虐待部属 ∧ 情节恶劣 ∧ （致人重伤 ∨ 造成其他严重后果）”；法定刑分基本档与致人死亡档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–60、60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbusingPowerMistreatingSubordinatesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbusingPowerMistreatingSubordinatesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第443条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abusing-power-mistreating-subordinates.json`](../../../data/semantic_coverage/criminal-abusing-power-mistreating-subordinates.json)。
