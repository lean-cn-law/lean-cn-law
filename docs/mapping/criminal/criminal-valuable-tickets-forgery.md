## 《刑法》第二百二十七条：伪造、倒卖伪造的有价票证罪与倒卖车票、船票罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百二十七条：伪造或者倒卖伪造的车票、船票、邮票或者其他有价票证，数额较大的，处二年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金；数额巨大的，处二年以上七年以下有期徒刑，并处票证价额一倍以上五倍以下罚金。倒卖车票、船票，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处票证价额一倍以上五倍以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金倍数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ValuableTicketsForgeryCrime` · 命名空间 `CnLaw.Semantics.CriminalValuableTicketsForgery`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第227条第一款（两档法定刑） | 构成要件成立 ∧ 数额较大 ∧ 未达巨大 → 基本档；构成要件成立 ∧ 数额巨大 → 加重档；两档互斥。 | `art227_penalty_tiers_iff`, `art227_penalty_tiers_negated_iff`, `art227_penalty_tiers_exclusive`, `art227_penalty_tiers_edges` |
| 第227条第一款基本档有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art227_basic_fixed_term_bounds_iff`, `art227_basic_fixed_term_bounds_negated_iff`, `art227_basic_fixed_term_bounds_edges` |
| 第227条第一款加重档有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（第99条“以上、以下”包括本数）。 | `art227_aggravated_fixed_term_bounds_iff`, `art227_aggravated_fixed_term_bounds_negated_iff`, `art227_aggravated_fixed_term_bounds_edges` |
| 第227条第一款罚金倍数幅度 | 票证价额 ≤ 罚金 ∧ 罚金 ≤ 5 × 票证价额（一倍以上五倍以下，含两端，以分为单位）。 | `art227_paragraph_one_fine_ratio_iff`, `art227_paragraph_one_fine_ratio_negated_iff`, `art227_paragraph_one_fine_ratio_edges` |
| 第227条第二款（构成要件） | 倒卖车票、船票 ∧ 情节严重 → 构成要件成立。 | `art227_paragraph_two_elements_iff`, `art227_paragraph_two_elements_negated_iff`, `art227_paragraph_two_elements_edges` |
| 第227条第二款有期徒刑幅度 | 三年以下为 6 至 36 个月；拘役、管制不在本模型。 | `art227_paragraph_two_fixed_term_bounds_iff`, `art227_paragraph_two_fixed_term_bounds_negated_iff`, `art227_paragraph_two_fixed_term_bounds_edges` |
| 第227条第二款罚金倍数幅度 | 票证价额 ≤ 罚金 ∧ 罚金 ≤ 5 × 票证价额（以分为单位）。 | `art227_paragraph_two_fine_ratio_iff`, `art227_paragraph_two_fine_ratio_negated_iff`, `art227_paragraph_two_fine_ratio_edges` |

**未纳入本模块。** “伪造或者倒卖伪造”“车票、船票、邮票或者其他有价票证”“数额较大”“数额巨大”“倒卖车票、船票”“情节严重”的认定，拘役、管制，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第一款法定刑分数额较大档与数额巨档（两档互斥，按条文文义将“数额巨大”作为“数额较大”之外的独立档次）；第二款构成要件为二要件合取；有期徒刑月数依第45条与第99条核定（6–24、24–84、6–36）；罚金为票证价额 1 倍至 5 倍的闭区间。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ValuableTicketsForgeryCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ValuableTicketsForgeryCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第227条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-valuable-tickets-forgery.json`](../../../data/semantic_coverage/criminal-valuable-tickets-forgery.json)。
