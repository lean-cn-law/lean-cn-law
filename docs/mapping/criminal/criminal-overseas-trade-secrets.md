## 《刑法》第二百一十九条之一：为境外窃取、刺探、收买、非法提供商业秘密罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十九条之一：为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密的，处五年以下有期徒刑，并处或者单处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime` · 命名空间 `CnLaw.Semantics.CriminalOverseasTradeSecrets`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第219条之一（两档法定刑） | 为境外的机构、组织、人员窃取、刺探、收买、非法提供商业秘密 ∧ 情节未达严重 → 五年以下有期徒刑，并处或者单处罚金；情节严重 → 五年以上有期徒刑，并处罚金；两档互斥。 | `art219_1_penalty_tiers_iff`, `art219_1_penalty_tiers_negated_iff`, `art219_1_penalty_tiers_exclusive`, `art219_1_penalty_tiers_edges` |
| 第219条之一有期徒刑幅度 | 基本档 6–60 个月；加重档 60–180 个月（第45条十五年上限）。 | `art219_1_basic_fixed_term_bounds_iff`, `art219_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |

**未纳入本模块。** “境外的机构、组织、人员”“窃取、刺探、收买、非法提供”“商业秘密”“情节严重”的认定与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第219条之一两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–60、60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OverseasTradeSecretsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第219条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-overseas-trade-secrets.json`](../../../data/semantic_coverage/criminal-overseas-trade-secrets.json)。
