## 《刑法》第四百四十五条：战时拒不救治伤病军人罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十五条：战时在救护治疗职位上，有条件救治而拒不救治危重伤病军人的，处五年以下有期徒刑或者拘役；造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRefusalToRescueSoldiersCrime` · 命名空间 `CnLaw.Semantics.CriminalWartimeRefusalToRescueSoldiers`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第445条（构成要件） | 战时在救护治疗职位上 ∧ 有条件救治 ∧ 拒不救治危重伤病军人 → 构成要件成立。 | `art445_elements_iff`, `art445_elements_negated_iff`, `art445_elements_edges` |
| 第445条（两档法定刑） | 构成要件成立 ∧ 未造成重残、死亡等 → 基本档（五年以下有期徒刑或者拘役）；构成要件成立 ∧ 造成伤病军人重残、死亡或者有其他严重情节 → 加重档（五年以上十年以下有期徒刑）；两档互斥。 | `art445_penalty_tiers_iff`, `art445_penalty_tiers_negated_iff`, `art445_penalty_tiers_exclusive`, `art445_penalty_tiers_edges` |
| 第445条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art445_basic_fixed_term_bounds_iff`, `art445_basic_fixed_term_bounds_negated_iff`, `art445_basic_fixed_term_bounds_edges` |
| 第445条加重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art445_aggravated_fixed_term_bounds_iff`, `art445_aggravated_fixed_term_bounds_negated_iff`, `art445_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “战时”“救护治疗职位”“有条件救治”“危重伤病军人”“重残、死亡”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役的具体适用，均由外部规范或事实核定。

**适用说明。** 第445条构成要件为三要件合取；法定刑分基本档与加重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–60、60–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRefusalToRescueSoldiersCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRefusalToRescueSoldiersCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第445条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-wartime-refusal-to-rescue-soldiers.json`](../../../data/semantic_coverage/criminal-wartime-refusal-to-rescue-soldiers.json)。
