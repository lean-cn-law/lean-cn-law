## 《刑法》第二百九十九条之一：侵害英雄烈士名誉、荣誉罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十九条之一：侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉，损害社会公共利益，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime` · 命名空间 `CnLaw.Semantics.CriminalHeroMartyrsReputation`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第299条之一（构成要件） | 侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉 ∧ 损害社会公共利益 ∧ 情节严重 → 构成要件成立。 | `art299_1_elements_iff`, `art299_1_elements_negated_iff`, `art299_1_elements_edges` |
| 第299条之一有期徒刑幅度 | 三年以下 = 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art299_1_fixed_term_bounds_iff`, `art299_1_fixed_term_bounds_negated_iff`, `art299_1_fixed_term_bounds_edges` |

**未纳入本模块。** “侮辱、诽谤或者以其他方式侵害英雄烈士的名誉、荣誉”“英雄烈士”“损害社会公共利益”“情节严重”的认定与宣告刑裁量，拘役、管制、剥夺政治权利，均由外部规范或事实核定。

**适用说明。** 第299条之一构成要件为三要件合取；有期徒刑月数依第45条与第99条核定（6–36）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第299条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-hero-martyrs-reputation.json`](../../../data/semantic_coverage/criminal-hero-martyrs-reputation.json)。
