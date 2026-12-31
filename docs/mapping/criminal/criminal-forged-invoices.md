## 《刑法》第二百零九条：伪造、擅自制造或者出售伪造、擅自制造的发票罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百零九条：伪造、擅自制造或者出售伪造、擅自制造的可以用于骗取出口退税、抵扣税款的其他发票的，处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金；数量巨大的，处三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金；数量特别巨大的，处七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。伪造、擅自制造或者出售伪造、擅自制造的前款规定以外的其他发票的，处二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金；情节严重的，处二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金数额核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ForgedInvoicesCrime` · 命名空间 `CnLaw.Semantics.CriminalForgedInvoices`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第209条第一款（构成要件） | （伪造、擅自制造或者出售伪造、擅自制造的）∧ 可以用于骗取出口退税、抵扣税款的其他发票 → 构成要件成立。 | `art209_paragraph_one_elements_iff`, `art209_paragraph_one_elements_negated_iff`, `art209_paragraph_one_elements_edges` |
| 第209条第一款基本档 | 构成要件成立 ∧ 未达数量巨大 ∧ 未达数量特别巨大 → 三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金。 | `art209_para1_basic_tier_iff`, `art209_para1_basic_tier_negated_iff`, `art209_para1_basic_tier_edges` |
| 第209条第一款数量巨大档 | 构成要件成立 ∧ 数量巨大 ∧ 未达特别巨大 → 三年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金。 | `art209_para1_huge_tier_iff`, `art209_para1_huge_tier_negated_iff`, `art209_para1_huge_tier_edges` |
| 第209条第一款数量特别巨大档 | 构成要件成立 ∧ 数量特别巨大 → 七年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产（没收财产不在本模型）；三档互斥。 | `art209_para1_especially_huge_tier_iff`, `art209_para1_especially_huge_tier_negated_iff`, `art209_para1_especially_huge_tier_edges` |
| 第209条第二款（构成要件） | （伪造、擅自制造或者出售伪造、擅自制造的）∧ 前款规定以外的其他发票 → 构成要件成立。 | `art209_paragraph_two_elements_iff`, `art209_paragraph_two_elements_negated_iff`, `art209_paragraph_two_elements_edges` |
| 第209条第二款基本档 | 构成要件成立 ∧ 情节未达严重 → 二年以下有期徒刑、拘役或者管制，并处或者单处一万元以上五万元以下罚金。 | `art209_para2_basic_tier_iff`, `art209_para2_basic_tier_negated_iff`, `art209_para2_basic_tier_edges` |
| 第209条第二款情节严重档 | 构成要件成立 ∧ 情节严重 → 二年以上七年以下有期徒刑，并处五万元以上五十万元以下罚金；两档互斥。 | `art209_para2_serious_tier_iff`, `art209_para2_serious_tier_negated_iff`, `art209_para2_serious_tier_edges` |
| 第209条第一款基本档有期徒刑幅度 | 6–36 个月。 | `art209Para1BasicFixedTermBounds_iff`, `art209Para1BasicFixedTermBounds_negated_iff`, `art209Para1BasicFixedTermBounds_edges` |
| 第209条第一款数量巨大档有期徒刑幅度 | 36–84 个月。 | `art209Para1HugeFixedTermBounds_iff`, `art209Para1HugeFixedTermBounds_negated_iff`, `art209Para1HugeFixedTermBounds_edges` |
| 第209条第一款数量特别巨大档有期徒刑幅度 | 84–180 个月（第45条十五年上限）。 | `art209Para1EspeciallyHugeFixedTermBounds_iff`, `art209Para1EspeciallyHugeFixedTermBounds_negated_iff`, `art209Para1EspeciallyHugeFixedTermBounds_edges` |
| 第209条第二款基本档有期徒刑幅度 | 6–24 个月。 | `art209Para2BasicFixedTermBounds_iff`, `art209Para2BasicFixedTermBounds_negated_iff`, `art209Para2BasicFixedTermBounds_edges` |
| 第209条第二款情节严重档有期徒刑幅度 | 24–84 个月。 | `art209Para2SeriousFixedTermBounds_iff`, `art209Para2SeriousFixedTermBounds_negated_iff`, `art209Para2SeriousFixedTermBounds_edges` |
| 第209条第一款基本档罚金幅度 | 20,000–200,000 元（二万元以上二十万元以下，含本数）。 | `art209Para1BasicFineBounds_iff`, `art209Para1BasicFineBounds_negated_iff`, `art209Para1BasicFineBounds_edges` |
| 第209条第一款数量巨大档罚金幅度 | 50,000–500,000 元。 | `art209Para1HugeFineBounds_iff`, `art209Para1HugeFineBounds_negated_iff`, `art209Para1HugeFineBounds_edges` |
| 第209条第二款基本档罚金幅度 | 10,000–50,000 元。 | `art209Para2BasicFineBounds_iff`, `art209Para2BasicFineBounds_negated_iff`, `art209Para2BasicFineBounds_edges` |
| 第209条第二款情节严重档罚金幅度 | 50,000–500,000 元。 | `art209Para2SeriousFineBounds_iff`, `art209Para2SeriousFineBounds_negated_iff`, `art209Para2SeriousFineBounds_edges` |

**未纳入本模块。** “伪造、擅自制造”“可以用于骗取出口退税、抵扣税款的其他发票”“前款规定以外的其他发票”“数量巨大”“数量特别巨大”“情节严重”的认定，拘役、管制、没收财产，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第209条第一款构成要件为（“或者”）∧ 专用发票要件，按数量分三档（基本档、数量巨大档、数量特别巨大档，互斥）；第二款构成要件为（“或者”）∧ 普通发票要件，分两档（基本档、情节严重档，互斥）；罚金按条文数额闭区间核定，有期徒刑月数依第45条与第99条核定（6–36、36–84、84–180、6–24、24–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForgedInvoicesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ForgedInvoicesCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第209条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-forged-invoices.json`](../../../data/semantic_coverage/criminal-forged-invoices.json)。
