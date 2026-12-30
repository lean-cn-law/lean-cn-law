## 《刑法》第一百七十五条：高利转贷罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十五条：第一款，以转贷牟利为目的，套取金融机构信贷资金高利转贷他人，违法所得数额较大的，处三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金；数额巨大的，处三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金。第二款，单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金倍数区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HighInterestRelendingCrime` · 命名空间 `CnLaw.Semantics.CriminalHighInterestRelending`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十五条第一款（构成要件） | 以转贷牟利为目的 ∧ 套取金融机构信贷资金 ∧ 高利转贷他人 ∧ 违法所得数额较大 → 构成要件成立；任一要件不成立的不成立。 | `art175_elements_iff`, `art175_elements_negated_iff`, `art175_elements_edges` |
| 第一百七十五条第一款（两档法定刑） | 构成要件成立 ∧ 违法所得数额巨大否定 → 基本档（三年以下有期徒刑或者拘役，并处违法所得一倍以上五倍以下罚金）；构成要件成立 ∧ 违法所得数额巨大成立 → 加重档（三年以上七年以下有期徒刑，并处违法所得一倍以上五倍以下罚金）；两档互斥。 | `art175_penalty_tiers_iff`, `art175_penalty_tiers_negated_iff`, `art175_penalty_tiers_exclusive`, `art175_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art175_basic_fixed_term_bounds_iff`, `art175_basic_fixed_term_bounds_negated_iff`, `art175_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art175_aggravated_fixed_term_bounds_iff`, `art175_aggravated_fixed_term_bounds_negated_iff`, `art175_aggravated_fixed_term_bounds_edges` |
| 罚金倍数区间 | 两档罚金均为违法所得一倍以上五倍以下：违法所得 × 1 ≤ 罚金 ≤ 违法所得 × 5（含本数，以整数分精确表示）；违法所得 0 分时仅罚金 0 分成立。 | `art175_fine_range_iff`, `art175_fine_range_negated_iff`, `art175_fine_range_edges` |
| 第一百七十五条第二款（单位犯罪） | 单位 ∧ 犯前款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员处三年以下有期徒刑或者拘役。 | `art175_unit_crime_iff`, `art175_unit_crime_negated_iff`, `art175_unit_crime_edges` |
| 单位犯罪责任人员有期徒刑幅度 | “处三年以下有期徒刑或者拘役”的有期徒刑部分为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art175_unit_responsible_fixed_term_bounds_iff`, `art175_unit_responsible_fixed_term_bounds_negated_iff`, `art175_unit_responsible_fixed_term_bounds_edges` |

**未纳入本模块。** “以转贷牟利为目的”“套取金融机构信贷资金”“高利转贷他人”“违法所得”“数额较大”“数额巨大”“单位”“直接负责的主管人员和其他直接责任人员”的认定（含具体数额标准），拘役、罚金数额的裁量、对单位判处罚金的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第175条第1款构成要件为四要件合取；两档法定刑按违法所得数额巨大成立与否排他划分；有期徒刑月数依第45条与第99条核定（6–36、36–84）；罚金两档同为违法所得一倍以上五倍以下，以整数分交叉相乘不等式核验；第2款为单位犯罪双罚转致，责任人员“三年以下”为 6–36 个月。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HighInterestRelendingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HighInterestRelendingCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第175条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-high-interest-relending.json`](../../../data/semantic_coverage/criminal-high-interest-relending.json)。
