## 《刑法》第二百二十三条：串通投标罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百二十三条：投标人相互串通投标报价，损害招标人或者其他投标人利益，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。投标人与招标人串通投标，损害国家、集体、公民的合法利益的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.BidRiggingCrime` · 命名空间 `CnLaw.Semantics.CriminalBidRigging`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百二十三条第一款（构成要件） | 投标人 ∧ 相互串通投标报价 ∧ 损害招标人或者其他投标人利益 ∧ 情节严重 → 构成要件成立；投标人主体、相互串通投标报价、损害招标人或者其他投标人利益或情节严重任一要件不成立的不成立。 | `art223_para1_elements_iff`, `art223_para1_elements_negated_iff`, `art223_para1_elements_edges` |
| 第二百二十三条第二款（构成要件） | 投标人 ∧ 与招标人串通投标 ∧ 损害国家、集体、公民的合法利益 → 情形成立；第2款条文未写明“情节严重”，不擅自添加该前提；任一要件不成立的不成立。 | `art223_para2_elements_iff`, `art223_para2_elements_negated_iff`, `art223_para2_elements_edges` |
| 第二百二十三条（处罚适用判定） | 九组输入中，任一款成立的五组适用，两款均否定的一组不适用。仅第1款否定而第2款未定、仅第2款否定而第1款未定、两款均未定的三组保留未定。 | `art223_penalty_application_iff`, `art223_penalty_application_negated_iff`, `art223_penalty_application_edges` |
| 有期徒刑幅度 | “处三年以下有期徒刑或者拘役”的有期徒刑部分为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art223_fixed_term_bounds_iff`, `art223_fixed_term_bounds_negated_iff`, `art223_fixed_term_bounds_edges` |

**未纳入本模块。** “投标人”“相互串通投标报价”“损害招标人或者其他投标人利益”“情节严重”“与招标人串通投标”“损害国家、集体、公民的合法利益”的认定，拘役、罚金数额的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第223条第1款构成要件为“投标人 ∧ 相互串通投标报价 ∧ 损害招标人或者其他投标人利益 ∧ 情节严重”；第2款构成要件为“投标人 ∧ 与招标人串通投标 ∧ 损害国家、集体、公民的合法利益”，条文未写明“情节严重”，模型不擅自添加该前提；处罚适用按两款情形的三值强 Kleene 析取判断；有期徒刑月数依第45条与第99条核定为 6–36 个月。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BidRiggingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BidRiggingCrime.lean --check-downstream`（结果见专题）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第223条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-bid-rigging.json`](../../../data/semantic_coverage/criminal-bid-rigging.json)。
