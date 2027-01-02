## 《刑法》第二百三十条：逃避商检罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百三十条：违反进出口商品检验法的规定，逃避商品检验，将必须经商检机构检验的进口商品未报经检验而擅自销售、使用，或者将必须经商检机构检验的出口商品未报经检验合格而擅自出口，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime` · 命名空间 `CnLaw.Semantics.CriminalEvadingCommodityInspection`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第230条（构成要件） | 违反进出口商品检验法的规定 ∧ 逃避商品检验 ∧ （未经检验擅自销售、使用进口商品或者在出口商品未报经检验合格而擅自出口） ∧ 情节严重 → 构成要件成立。 | `art230_elements_iff`, `art230_elements_negated_iff`, `art230_elements_edges` |
| 第230条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art230_fixed_term_bounds_iff`, `art230_fixed_term_bounds_negated_iff`, `art230_fixed_term_bounds_edges` |

**未纳入本模块。** “违反进出口商品检验法的规定”“逃避商品检验”“必须经商检机构检验的进口/出口商品”“擅自销售、使用/擅自出口”“情节严重”的认定，拘役、罚金，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第230条构成要件为四要件合取；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EvadingCommodityInspectionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EvadingCommodityInspectionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第230条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-evading-commodity-inspection.json`](../../../data/semantic_coverage/criminal-evading-commodity-inspection.json)。
