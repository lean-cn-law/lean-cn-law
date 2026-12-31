## 《刑法》第二百二十八条：非法转让、倒卖土地使用权罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百二十八条：以牟利为目的，违反土地管理法规，非法转让、倒卖土地使用权，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处非法转让、倒卖土地使用权价额百分之五以上百分之二十以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金比例核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LandUseRightsDealingCrime` · 命名空间 `CnLaw.Semantics.CriminalLandUseRightsDealing`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第228条（构成要件） | 以牟利为目的 ∧ 违反土地管理法规 ∧ 非法转让、倒卖土地使用权 → 构成要件成立。 | `art228_elements_iff`, `art228_elements_negated_iff`, `art228_elements_edges` |
| 第228条（两档法定刑） | 构成要件成立 ∧ 情节严重 ∧ 未达特别严重 → 基本档；构成要件成立 ∧ 情节特别严重 → 加重档；两档互斥。 | `art228_penalty_tiers_iff`, `art228_penalty_tiers_negated_iff`, `art228_penalty_tiers_exclusive`, `art228_penalty_tiers_edges` |
| 第228条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art228_basic_fixed_term_bounds_iff`, `art228_basic_fixed_term_bounds_negated_iff`, `art228_basic_fixed_term_bounds_edges` |
| 第228条加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art228_aggravated_fixed_term_bounds_iff`, `art228_aggravated_fixed_term_bounds_negated_iff`, `art228_aggravated_fixed_term_bounds_edges` |
| 第228条罚金比例幅度 | 5 × 价额 ≤ 100 × 罚金 ∧ 100 × 罚金 ≤ 20 × 价额（价额百分之五以上百分之二十以下，含两端，以分为单位）。 | `art228_fine_ratio_bounds_iff`, `art228_fine_ratio_bounds_negated_iff`, `art228_fine_ratio_bounds_edges` |

**未纳入本模块。** “以牟利为目的”“违反土地管理法规”“非法转让、倒卖土地使用权”“情节严重”“情节特别严重”的认定，拘役，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第228条构成要件为三要件合取；法定刑分情节严重档与情节特别严重档（两档互斥，按条文文义将“特别严重”作为“严重”之外的独立档次）；有期徒刑月数依第45条与第99条核定（6–36、36–84）；罚金为价额 5% 至 20% 的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LandUseRightsDealingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LandUseRightsDealingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第228条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-land-use-rights-dealing.json`](../../../data/semantic_coverage/criminal-land-use-rights-dealing.json)。
