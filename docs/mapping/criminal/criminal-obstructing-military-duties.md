## 《刑法》第四百二十六条：阻碍军人执行职务罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十六条：以暴力、威胁方法，阻碍指挥人员或者值班、值勤人员执行职务的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。战时从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingMilitaryDutiesCrime` · 命名空间 `CnLaw.Semantics.CriminalObstructingMilitaryDuties`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第426条（构成要件） | 以暴力、威胁方法 ∧ 阻碍指挥人员或者值班、值勤人员执行职务 → 构成要件成立。 | `art426_elements_iff`, `art426_elements_negated_iff`, `art426_elements_edges` |
| 第426条（加重档次） | 构成要件成立 ∧ 情节严重 ∧ 情节特别严重未成立 → 情节严重档（五年以上十年以下有期徒刑）；构成要件成立 ∧ 情节严重 ∧ 情节特别严重 → 情节特别严重档（十年以上有期徒刑或者无期徒刑）；两档互斥。 | `art426_serious_tiers_iff`, `art426_serious_tiers_negated_iff`, `art426_serious_tiers_exclusive`, `art426_serious_tiers_edges` |
| 第426条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art426_basic_fixed_term_bounds_iff`, `art426_basic_fixed_term_bounds_negated_iff`, `art426_basic_fixed_term_bounds_edges` |
| 第426条情节严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art426_serious_fixed_term_bounds_iff`, `art426_serious_fixed_term_bounds_negated_iff`, `art426_serious_fixed_term_bounds_edges` |
| 第426条情节特别严重档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑不在本模型。 | `art426_especially_serious_fixed_term_bounds_iff`, `art426_especially_serious_fixed_term_bounds_negated_iff`, `art426_especially_serious_fixed_term_bounds_edges` |

**未纳入本模块。** “暴力、威胁方法”“指挥人员”“值班、值勤人员”“执行职务”“情节严重”“情节特别严重”“战时从重”的认定，无期徒刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第426条构成要件为“以暴力、威胁方法 ∧ 阻碍指挥人员或者值班、值勤人员执行职务”；法定刑分基本档、情节严重档与情节特别严重档；加重档次模型以“情节严重 ∧ 情节特别严重未成立”为情节严重档、“情节严重 ∧ 情节特别严重”为特别严重档（两档互斥，模型假设情节特别严重以情节严重为前提）；“战时从重处罚”不在本模型；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingMilitaryDutiesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingMilitaryDutiesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第426条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-obstructing-military-duties.json`](../../../data/semantic_coverage/criminal-obstructing-military-duties.json)。
