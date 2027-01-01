## 《刑法》第二百六十二条之一：组织残疾人、儿童乞讨罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十二条之一：以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime` · 命名空间 `CnLaw.Semantics.CriminalOrganizingBegging`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第262条之一（两档法定刑） | 以暴力、胁迫手段组织残疾人或者不满十四周岁的未成年人乞讨 ∧ 情节未达严重 → 三年以下有期徒刑或者拘役，并处罚金；情节严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art262_1_penalty_tiers_iff`, `art262_1_penalty_tiers_negated_iff`, `art262_1_penalty_tiers_exclusive`, `art262_1_penalty_tiers_edges` |
| 第262条之一（年龄要件） | 组织乞讨 ∧ 被组织者年龄 < 14 周岁 → 属于“不满十四周岁的未成年人”要件。 | `art262_1_minor_begging_age_iff`, `art262_1_minor_begging_age_negated_iff`, `art262_1_minor_begging_age_edges` |
| 第262条之一有期徒刑幅度 | 基本档 6–36 个月；加重档 36–84 个月。 | `art262_1_basic_fixed_term_bounds_iff`, `art262_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |

**未纳入本模块。** “暴力、胁迫手段”“组织乞讨”“残疾人”“情节严重”的认定，残疾人身份要件（非年龄数值），宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第262条之一两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）；“不满十四周岁”单列年龄数值模型（年龄 < 14）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingBeggingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第262条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organizing-begging.json`](../../../data/semantic_coverage/criminal-organizing-begging.json)。
