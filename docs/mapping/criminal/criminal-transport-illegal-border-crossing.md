## 《刑法》第三百二十一条：运送他人偷越国（边）境罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十一条第一款：运送他人偷越国（边）境的，处五年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处五年以上十年以下有期徒刑，并处罚金：（一）多次实施运送行为或者运送人数众多的；（二）所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果的；（三）违法所得数额巨大的；（四）有其他特别严重情节的。第二款：在运送他人偷越国（边）境中造成被运送人重伤、死亡，或者以暴力、威胁方法抗拒检查的，处七年以上有期徒刑，并处罚金。第三款：犯前两款罪，对被运送人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、伤害等犯罪行为的，依照数罪并罚的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TransportIllegalBorderCrossingCrime` · 命名空间 `CnLaw.Semantics.CriminalTransportIllegalBorderCrossing`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十一条第1款（构成要件） | 运送他人 ∧ 被运送者偷越国（边）境 → 构成要件成立。 | `art321_1_elements_iff`, `art321_1_elements_negated_iff`, `art321_1_elements_edges` |
| 第三百二十一条第1款（四项加重情形） | 多次实施运送行为 ∨ 运送人数众多 ∨ 所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果 ∨ 违法所得数额巨大 ∨ 其他特别严重情节 → 加重情形成立；第（四）项为兜底。 | `art321_1_aggravating_circumstances_iff`, `art321_1_aggravating_circumstances_negated_iff`, `art321_1_aggravating_circumstances_edges` |
| 第三百二十一条第1款（两档法定刑） | 构成要件成立 ∧ 加重情形否定 → 五年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立 ∧ 加重情形 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art321_1_penalty_tiers_iff`, `art321_1_penalty_tiers_negated_iff`, `art321_1_penalty_tiers_exclusive`, `art321_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art321_1_basic_fixed_term_bounds_iff`, `art321_1_basic_fixed_term_bounds_negated_iff`, `art321_1_basic_fixed_term_bounds_edges` |
| 第1款加重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）。 | `art321_1_aggravated_fixed_term_bounds_iff`, `art321_1_aggravated_fixed_term_bounds_negated_iff`, `art321_1_aggravated_fixed_term_bounds_edges` |
| 第三百二十一条第2款（加重情形） | 在运送他人偷越国（边）境中 ∧（造成被运送人重伤 ∨ 死亡 ∨ 以暴力、威胁方法抗拒检查）→ 第2款加重情形成立。 | `art321_2_serious_consequence_or_resistance_iff`, `art321_2_serious_consequence_or_resistance_negated_iff`, `art321_2_serious_consequence_or_resistance_edges` |
| 第2款有期徒刑幅度 | 七年以上为 84 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）；罚金不在本模型。 | `art321_2_fixed_term_bounds_iff`, `art321_2_fixed_term_bounds_negated_iff`, `art321_2_fixed_term_bounds_edges` |
| 第三百二十一条第3款（数罪并罚规则） | 犯前两款罪 ∧（对被运送人有杀害、伤害、强奸、拐卖等犯罪行为 ∨ 对检查人员有杀害、伤害等犯罪行为）→ 依照数罪并罚的规定处罚；“等犯罪行为”保留为兜底。 | `art321_3_combined_punishment_rule_iff`, `art321_3_combined_punishment_rule_negated_iff`, `art321_3_combined_punishment_rule_edges` |

**未纳入本模块。** “运送他人”“偷越国（边）境”“多次实施运送行为”“运送人数众多”“具备必要的安全条件，足以造成严重后果”“违法所得数额巨大”“其他特别严重情节”“重伤、死亡”“暴力、威胁方法”“抗拒检查”“杀害、伤害、强奸、拐卖等犯罪行为”的认定，拘役、管制与罚金，自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第321条第1款构成要件为“运送他人 ∧ 被运送者偷越国（边）境”；四项加重情形为“多次实施运送行为 ∨ 运送人数众多 ∨ 所使用的船只、车辆等交通工具不具备必要的安全条件，足以造成严重后果 ∨ 违法所得数额巨大 ∨ 其他特别严重情节”；两档法定刑为“五年以下有期徒刑、拘役或者管制”与“五年以上十年以下有期徒刑”；第2款加重情形为“在运送他人偷越国（边）境中 ∧（造成被运送人重伤 ∨ 死亡 ∨ 以暴力、威胁方法抗拒检查）”，法定刑为“七年以上有期徒刑”；第3款为“犯前两款罪 ∧（对被运送人有杀害、伤害、强奸、拐卖等犯罪行为 ∨ 对检查人员有杀害、伤害等犯罪行为）→ 依照数罪并罚的规定处罚”；有期徒刑月数依第45条与第99条核定（6–60、60–120、84–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TransportIllegalBorderCrossingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TransportIllegalBorderCrossingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第321条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-transport-illegal-border-crossing.json`](../../../data/semantic_coverage/criminal-transport-illegal-border-crossing.json)。
