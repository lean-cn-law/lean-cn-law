## 《刑法》第一百一十一条：为境外窃取、刺探、收买、非法提供国家秘密、情报罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百一十一条：为境外的机构、组织、人员窃取、刺探、收买、非法提供国家秘密或者情报的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑；情节较轻的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OverseasSecretsCrime` · 命名空间 `CnLaw.Semantics.CriminalOverseasSecrets`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第111条（构成要件） | 为境外的机构、组织、人员 ∧ 窃取、刺探、收买、非法提供国家秘密或者情报 → 构成要件成立。 | `art111_elements_iff`, `art111_elements_negated_iff`, `art111_elements_edges` |
| 第111条情节特别严重档 | 构成要件成立 ∧ 情节特别严重 → 十年以上有期徒刑或者无期徒刑；构成要件成立 ∧ 非情节特别严重 → 基本档或者情节较轻档；二者互斥。 | `art111_especially_serious_tiers_iff`, `art111_especially_serious_tiers_negated_iff`, `art111_especially_serious_tiers_exclusive`, `art111_especially_serious_tiers_edges` |
| 第111条情节较轻档 | 构成要件成立 ∧ 情节较轻 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立 ∧ 非情节较轻 → 基本档或者情节特别严重档；二者互斥。 | `art111_minor_tiers_iff`, `art111_minor_tiers_negated_iff`, `art111_minor_tiers_exclusive`, `art111_minor_tiers_edges` |
| 第111条基本档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art111_basic_fixed_term_bounds_iff`, `art111_basic_fixed_term_bounds_negated_iff`, `art111_basic_fixed_term_bounds_edges` |
| 第111条情节特别严重档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑不在本模型。 | `art111_especially_serious_fixed_term_bounds_iff`, `art111_especially_serious_fixed_term_bounds_negated_iff`, `art111_especially_serious_fixed_term_bounds_edges` |
| 第111条情节较轻档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art111_minor_fixed_term_bounds_iff`, `art111_minor_fixed_term_bounds_negated_iff`, `art111_minor_fixed_term_bounds_edges` |

**未纳入本模块。** “境外机构、组织、人员”“窃取、刺探、收买、非法提供”“国家秘密或者情报”“情节特别严重”“情节较轻”的认定，无期徒刑、拘役、管制、剥夺政治权利，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第111条构成要件为二要件合取（第二要件聚合条文明列的四种行为方式与两类对象）；情节以“情节特别严重”“情节较轻”两项独立加重/减轻情节建模（二者互斥）；有期徒刑月数依第45条与第99条核定（60–120、120–180、6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasSecretsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OverseasSecretsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第111条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-overseas-secrets.json`](../../../data/semantic_coverage/criminal-overseas-secrets.json)。
