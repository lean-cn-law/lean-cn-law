## 《刑法》第一百零四条：武装叛乱、暴乱罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零四条：组织、策划、实施武装叛乱或者武装暴乱的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵进行武装叛乱或者武装暴乱的，依照前款的规定从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ArmedRebellionAndRiotCrime` · 命名空间 `CnLaw.Semantics.CriminalArmedRebellionAndRiot`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第104条第一款（构成要件） | 组织、策划、实施 ∧ 武装叛乱或者武装暴乱 → 构成要件成立。 | `art104_paragraph_one_elements_iff`, `art104_paragraph_one_elements_negated_iff`, `art104_paragraph_one_elements_edges` |
| 第104条第二款（构成要件） | 策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵 ∧ 进行武装叛乱或者武装暴乱 → 依照前款的规定从重处罚。 | `art104_paragraph_two_elements_iff`, `art104_paragraph_two_elements_negated_iff`, `art104_paragraph_two_elements_edges` |
| 第104条首要分子或者罪行重大档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑不在本模型。 | `art104_ringleader_tier_bounds_iff`, `art104_ringleader_tier_bounds_negated_iff`, `art104_ringleader_tier_bounds_edges` |
| 第104条积极参加档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）。 | `art104_active_participant_tier_bounds_iff`, `art104_active_participant_tier_bounds_negated_iff`, `art104_active_participant_tier_bounds_edges` |
| 第104条其他参加档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art104_other_participant_tier_bounds_iff`, `art104_other_participant_tier_bounds_negated_iff`, `art104_other_participant_tier_bounds_edges` |

**未纳入本模块。** “组织、策划、实施”“武装叛乱或者武装暴乱”“策动、胁迫、勾引、收买”“国家机关工作人员、武装部队人员、人民警察、民兵”的认定，无期徒刑、拘役、管制、剥夺政治权利，第二款“从重处罚”的幅度，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第104条两款构成要件各为二要件合取；第一款三个法定刑档次的有期徒刑幅度依第45条与第99条核定（120–180、36–120、6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArmedRebellionAndRiotCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ArmedRebellionAndRiotCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第104条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-armed-rebellion-and-riot.json`](../../../data/semantic_coverage/criminal-armed-rebellion-and-riot.json)。
