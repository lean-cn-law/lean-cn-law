## 《刑法》第二百零三条：逃避追缴欠税罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百零三条：纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，致使税务机关无法追缴欠缴的税款，数额在一万元以上不满十万元的，处三年以下有期徒刑或者拘役，并处或者单处欠缴税款一倍以上五倍以下罚金；数额在十万元以上的，处三年以上七年以下有期徒刑，并处欠缴税款一倍以上五倍以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源；第二百一十一条规定单位犯第203条规定之罪的转致处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EvadingTaxRecoveryCrime` · 命名空间 `CnLaw.Semantics.CriminalEvadingTaxRecovery`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百零三条（构成要件） | 纳税人 ∧ 欠缴应纳税款 ∧ 采取转移或者隐匿财产的手段 ∧ 致使税务机关无法追缴 → 逃避追缴欠税罪构成要件成立；四项之一不成立的不成立。 | `art203_elements_iff`, `art203_elements_negated_iff`, `art203_elements_edges` |
| 第二百零三条（两档法定刑） | 构成要件成立 ∧ 无法追缴的欠缴税款在一万元以上不满十万元（1_000_000 ≤ 数额 < 10_000_000 分）→ 基本档；构成要件成立 ∧ 十万元以上（10_000_000 分以上）→ 三年以上七年以下档；两档互斥。 | `art203_penalty_tiers_iff`, `art203_penalty_tiers_negated_iff`, `art203_penalty_tiers_exclusive`, `art203_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art203_basic_fixed_term_bounds_iff`, `art203_basic_fixed_term_bounds_negated_iff`, `art203_basic_fixed_term_bounds_edges` |
| 数额十万元以上档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art203_serious_fixed_term_bounds_iff`, `art203_serious_fixed_term_bounds_negated_iff`, `art203_serious_fixed_term_bounds_edges` |
| 罚金幅度 | 欠缴税款须大于零，罚金为欠缴税款的一倍以上五倍以下（欠缴税款 ≤ 罚金 ≤ 5 × 欠缴税款）；基本档“并处或者单处”与第二档“并处”的具体适用不在本模型。 | `art203_fine_range_iff`, `art203_fine_range_negated_iff`, `art203_fine_range_edges` |
| 第二百一十一条（单位犯罪转致） | 单位 ∧ 犯第203条规定之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第203条的规定处罚。 | `art211_1_unit_crime_for_art203_iff`, `art211_1_unit_crime_for_art203_negated_iff`, `art211_1_unit_crime_for_art203_edges` |

**未纳入本模块。** “纳税人”“欠缴应纳税款”“转移或者隐匿财产”“致使税务机关无法追缴”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、基本档“并处或者单处”与第二档“并处”罚金的适用方式，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第203条构成要件为“纳税人 ∧ 欠缴应纳税款 ∧ 转移或者隐匿财产 ∧ 致使无法追缴”；两档法定刑按无法追缴的欠缴税款数额划分：一万元以上不满十万元为基本档，十万元以上为三年以上七年以下档，两档互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）；罚金为欠缴税款一倍以上五倍以下。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingTaxRecoveryCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingTaxRecoveryCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第203条.md`、`第211条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-evading-tax-recovery.json`](../../../data/semantic_coverage/criminal-evading-tax-recovery.json)。
