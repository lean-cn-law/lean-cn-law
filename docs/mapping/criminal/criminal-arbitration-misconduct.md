## 《刑法》第三百九十九条之一：枉法仲裁罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百九十九条之一：依法承担仲裁职责的人员，在仲裁活动中故意违背事实和法律作枉法裁决，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime` · 命名空间 `CnLaw.Semantics.CriminalArbitrationMisconduct`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第399条之一（两档法定刑） | 依法承担仲裁职责的人员在仲裁活动中故意违背事实和法律作枉法裁决 ∧ 情节严重 ∧ 未达特别严重 → 三年以下有期徒刑或者拘役；情节特别严重 → 三年以上七年以下有期徒刑；两档互斥。 | `art399_1_penalty_tiers_iff`, `art399_1_penalty_tiers_negated_iff`, `art399_1_penalty_tiers_exclusive`, `art399_1_penalty_tiers_edges` |
| 第399条之一有期徒刑幅度 | 基本档 6–36 个月；加重档 36–84 个月。 | `art399_1_basic_fixed_term_bounds_iff`, `art399_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |

**未纳入本模块。** “依法承担仲裁职责的人员”“仲裁活动”“故意违背事实和法律作枉法裁决”“情节严重”“情节特别严重”的认定与宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第399条之一两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ArbitrationMisconductCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第399条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-arbitration-misconduct.json`](../../../data/semantic_coverage/criminal-arbitration-misconduct.json)。
