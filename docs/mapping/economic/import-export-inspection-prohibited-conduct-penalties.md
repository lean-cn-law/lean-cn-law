## 《进出口商品检验法》第三十三条：禁止性行为、行政罚款与刑事责任

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第三十三条规定进口或出口掺杂掺假、以假充真、以次充好或以不合格冒充合格商品的，由商检机构责令停止进出口、没收违法所得并处货值金额百分之五十以上三倍以下罚款；构成犯罪依法追究刑事责任。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条（四种禁止性行为） | 掺杂掺假、以假充真、以次充好、以不合格冒充合格任一成立 → 第33条禁止性行为成立。 | `art33_prohibited_conduct_iff`, `art33_prohibited_conduct_negated_iff`, `art33_prohibited_conduct_edges` |
| 第33条（行政责任与罚款幅度） | 未从事禁止性行为 ∨ 责令停止进出口 ∧ 没收违法所得 ∧ 罚款在货值50%以上3倍以下 → 行政责任要求成立。 | `art33_penalties_and_fine_range_iff`, `art33_penalties_and_fine_range_negated_iff`, `art33_penalties_and_fine_range_edges` |
| 第33条（刑事责任） | 未构成犯罪 ∨ 构成犯罪时依法追究刑事责任 → 刑事责任要求成立。 | `art33_criminal_liability_iff`, `art33_criminal_liability_negated_iff`, `art33_criminal_liability_edges` |

**未纳入本模块。** 四种行为、责令、没收、货值与罚款数额及犯罪构成的认定，均由外部事实或有权解释核定。

**数值建模。** 货值金额与罚款金额均以整数分计；罚款幅度以精确 `Nat` 条件 `货值*50 ≤ 罚款*100 ∧ 罚款 ≤ 货值*3` 判断（含本数），边界测试覆盖第50%与第3倍上下界。

**适用说明。** 第33条分行为、行政责任、刑事责任建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-prohibited-conduct-penalties.json`](../../../data/semantic_coverage/import-export-inspection-prohibited-conduct-penalties.json)。
