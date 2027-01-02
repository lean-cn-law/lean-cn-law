## 《刑法》第三百七十二条：冒充军人招摇撞骗罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十二条：冒充军人招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime` · 命名空间 `CnLaw.Semantics.CriminalImpersonatingMilitarySwindle`。

第372条已有 [`art372ImpersonationModel`](../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean)。联合定理 `art368_and_art372_tiers_iff` 登记在[覆盖分片](../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json)的第368条名下。既有模型给出整句量刑带，基本档 0–36 个月含拘役、管制或单处剥夺政治权利，情节严重档 36–120 个月。本模块用三值分别核验两档是否适用，只对有期徒刑核验月数，基本档 6–36 个月，情节严重档 36–120 个月。构成要件成立而情节严重未定时，既有模型选基本档，本模块两档均未定。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第372条（构成要件） | 冒充军人 ∧ 招摇撞骗 → 构成要件成立。 | `art372_elements_iff`, `art372_elements_negated_iff`, `art372_elements_edges` |
| 第372条（两档法定刑） | 构成要件成立 ∧ 不属情节严重 → 基本档（三年以下有期徒刑、拘役、管制或者剥夺政治权利）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上十年以下有期徒刑）；两档互斥。 | `art372_penalty_tiers_iff`, `art372_penalty_tiers_negated_iff`, `art372_penalty_tiers_exclusive`, `art372_penalty_tiers_edges` |
| 第372条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art372_basic_fixed_term_bounds_iff`, `art372_basic_fixed_term_bounds_negated_iff`, `art372_basic_fixed_term_bounds_edges` |
| 第372条情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）。 | `art372_aggravated_fixed_term_bounds_iff`, `art372_aggravated_fixed_term_bounds_negated_iff`, `art372_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “军人”“冒充”“招摇撞骗”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役、管制、剥夺政治权利的具体适用，均由外部规范或事实核定。

**适用说明。** 第372条构成要件为“冒充军人 ∧ 招摇撞骗”；法定刑分基本档与情节严重档（两档互斥）；有期徒刑月数依第45条与第99条核定（6–36、36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonatingMilitarySwindleCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonatingMilitarySwindleCrime.lean --check-downstream`（本地按默认上限选取 24 个变异，全部有效且均被拦截）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第372条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-impersonating-military-swindle.json`](../../../data/semantic_coverage/criminal-impersonating-military-swindle.json)。
