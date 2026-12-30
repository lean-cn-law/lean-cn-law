## 《刑法》第二百八十四条：非法使用窃听、窃照专用器材罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十四条：非法使用窃听、窃照专用器材，造成严重后果的，处二年以下有期徒刑、拘役或者管制。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime` · 命名空间 `CnLaw.Semantics.CriminalEavesdroppingEquipment`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百八十四条（构成要件） | 非法使用窃听、窃照专用器材 ∧ 造成严重后果 → 构成要件成立。 | `art284_eavesdropping_equipment_elements_iff`, `art284_eavesdropping_equipment_elements_negated_iff`, `art284_eavesdropping_equipment_elements_edges` |
| 第284条有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art284_fixed_term_bounds_iff`, `art284_fixed_term_bounds_negated_iff`, `art284_fixed_term_bounds_edges` |

**未纳入本模块。** “窃听、窃照专用器材”“非法使用”“造成严重后果”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第284条构成要件为“非法使用窃听、窃照专用器材 ∧ 造成严重后果”；有期徒刑月数依第45条与第99条核定（6–24）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EavesdroppingEquipmentCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EavesdroppingEquipmentCrime.lean --check-downstream`（生成 19 个候选：19 有效、0 无效；拦截 19/19，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第284条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-eavesdropping-equipment.json`](../../../data/semantic_coverage/criminal-eavesdropping-equipment.json)。
