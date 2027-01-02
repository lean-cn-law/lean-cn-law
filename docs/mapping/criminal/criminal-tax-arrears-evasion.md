## 《刑法》第二百零三条：逃避追缴欠税罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百零三条：纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金倍数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TaxArrearsEvasionCrime` · 命名空间 `CnLaw.Semantics.CriminalTaxArrearsEvasion`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第203条（构成要件） | 纳税人欠缴应纳税款 ∧ 采取转移或者隐匿财产的手段 ∧ 致使税务机关无法追缴欠缴的税款 → 构成要件成立。 | `art203_elements_iff`, `art203_elements_negated_iff`, `art203_elements_edges` |
| 第203条基本档数额（一万元以上不满十万元） | 10,000 ≤ 数额 < 100,000 元。 | `art203_basic_amount_tier_iff`, `art203_basic_amount_tier_negated_iff`, `art203_basic_amount_tier_edges` |
| 第203条加重档数额（十万元以上） | 100,000 ≤ 数额 元；与基本档互斥（`art203_amount_tiers_exclusive`）。 | `art203_aggravated_amount_tier_iff`, `art203_aggravated_amount_tier_negated_iff`, `art203_aggravated_amount_tier_edges` |
| 第203条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art203_basic_fixed_term_bounds_iff`, `art203_basic_fixed_term_bounds_negated_iff`, `art203_basic_fixed_term_bounds_edges` |
| 第203条加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art203_aggravated_fixed_term_bounds_iff`, `art203_aggravated_fixed_term_bounds_negated_iff`, `art203_aggravated_fixed_term_bounds_edges` |
| 第203条罚金倍数幅度 | 欠缴税款 ≤ 罚金 ∧ 罚金 ≤ 5 × 欠缴税款（一倍以上五倍以下，含两端，以分为单位）。 | `art203_fine_ratio_bounds_iff`, `art203_fine_ratio_bounds_negated_iff`, `art203_fine_ratio_bounds_edges` |

**未纳入本模块。** “转移或者隐匿财产的手段”“致使税务机关无法追缴”“数额”的认定，拘役，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第203条构成要件为三要件合取；数额档次（10,000 ≤ 数额 < 100,000 与 ≥ 100,000）互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）；罚金为欠缴税款 1 倍至 5 倍的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TaxArrearsEvasionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TaxArrearsEvasionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第203条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-tax-arrears-evasion.json`](../../../data/semantic_coverage/criminal-tax-arrears-evasion.json)。
