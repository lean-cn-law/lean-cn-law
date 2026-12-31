## 《刑法》第二百七十六条之一：拒不支付劳动报酬罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十六条之一：以转移财产、逃匿等方法逃避支付劳动者的劳动报酬或者有能力支付而不支付劳动者的劳动报酬，数额较大，经政府有关部门责令支付仍不支付的，处三年以下有期徒刑或者拘役，并处或者单处罚金；造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。有前两款行为，尚未造成严重后果，在提起公诉前支付劳动者的劳动报酬，并依法承担相应赔偿责任的，可以减轻或者免除处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime` · 命名空间 `CnLaw.Semantics.CriminalUnpaidLaborRemuneration`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第276条之一第一款（构成要件） | （以转移财产、逃匿等方法逃避支付或者有能力支付而不支付劳动者的劳动报酬） ∧ 数额较大 ∧ 经政府有关部门责令支付仍不支付 → 构成要件成立。 | `art276_1_elements_iff`, `art276_1_elements_negated_iff`, `art276_1_elements_edges` |
| 第276条之一第一款（两档法定刑） | 构成要件成立 ∧ 未造成严重后果 → 三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立 ∧ 造成严重后果 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art276_1_penalty_tiers_iff`, `art276_1_penalty_tiers_negated_iff`, `art276_1_penalty_tiers_exclusive`, `art276_1_penalty_tiers_edges` |
| 第276条之一第一款有期徒刑幅度 | 基本档 6–36 个月；加重档 36–84 个月。 | `art276_1_basic_fixed_term_bounds_iff`, `art276_1_aggravated_fixed_term_bounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第276条之一第二款（单位犯罪） | 单位犯前款罪 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照前款处罚。 | `art276_1_unit_crime_iff`, `art276_1_unit_crime_negated_iff`, `art276_1_unit_crime_edges` |
| 第276条之一第三款（从宽） | 有前两款行为 ∧ 尚未造成严重后果 ∧ 在提起公诉前支付劳动者的劳动报酬 ∧ 并依法承担相应赔偿责任 → 可以减轻或者免除处罚。 | `art276_1_mitigation_iff`, `art276_1_mitigation_negated_iff`, `art276_1_mitigation_edges` |

**未纳入本模块。** “数额较大”“经政府有关部门责令支付”“造成严重后果”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役，均由外部规范或事实核定。

**适用说明。** 第276条之一第一款构成要件为三要件合取，两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36、36–84）；第二款单位犯罪；第三款从宽为四要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第276条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unpaid-labor-remuneration.json`](../../../data/semantic_coverage/criminal-unpaid-labor-remuneration.json)。
