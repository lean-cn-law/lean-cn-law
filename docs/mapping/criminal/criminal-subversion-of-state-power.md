## 《刑法》第一百零五条：颠覆国家政权罪与煽动颠覆国家政权罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零五条：组织、策划、实施颠覆国家政权、推翻社会主义制度的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。以造谣、诽谤或者其他方式煽动颠覆国家政权、推翻社会主义制度的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；首要分子或者罪行重大的，处五年以上有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SubversionOfStatePowerCrime` · 命名空间 `CnLaw.Semantics.CriminalSubversionOfStatePower`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第105条第一款（构成要件） | 组织、策划、实施 ∧ 颠覆国家政权、推翻社会主义制度 → 构成要件成立。 | `art105_paragraph_one_elements_iff`, `art105_paragraph_one_elements_negated_iff`, `art105_paragraph_one_elements_edges` |
| 第105条第二款（构成要件） | 以造谣、诽谤或者其他方式 ∧ 煽动颠覆国家政权、推翻社会主义制度 → 构成要件成立。 | `art105_paragraph_two_elements_iff`, `art105_paragraph_two_elements_negated_iff`, `art105_paragraph_two_elements_edges` |
| 第105条第一款首要分子或者罪行重大档有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月；无期徒刑不在本模型。 | `art105_ringleader_tier_bounds_iff`, `art105_ringleader_tier_bounds_negated_iff`, `art105_ringleader_tier_bounds_edges` |
| 第105条第一款积极参加档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月。 | `art105_active_participant_tier_bounds_iff`, `art105_active_participant_tier_bounds_negated_iff`, `art105_active_participant_tier_bounds_edges` |
| 第105条第一款其他参加档有期徒刑幅度 | 三年以下为 6 至 36 个月；拘役、管制、剥夺政治权利不在本模型。 | `art105_other_participant_tier_bounds_iff`, `art105_other_participant_tier_bounds_negated_iff`, `art105_other_participant_tier_bounds_edges` |
| 第105条第二款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月；拘役、管制、剥夺政治权利不在本模型。 | `art105_incitement_basic_bounds_iff`, `art105_incitement_basic_bounds_negated_iff`, `art105_incitement_basic_bounds_edges` |
| 第105条第二款首要分子或者罪行重大档有期徒刑幅度 | 五年以上有期徒刑依第45条上限十五年为 60 至 180 个月。 | `art105_incitement_aggravated_bounds_iff`, `art105_incitement_aggravated_bounds_negated_iff`, `art105_incitement_aggravated_bounds_edges` |

**未纳入本模块。** “组织、策划、实施”“颠覆国家政权、推翻社会主义制度”“造谣、诽谤或者其他方式”“煽动”“首要分子或者罪行重大的”“积极参加”“其他参加”的认定，无期徒刑、拘役、管制、剥夺政治权利，第一款三档与第二款两档之间的档次互斥选择，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第105条两款构成要件各为二要件合取；各法定刑档次的有期徒刑幅度依第45条与第99条核定（120–180、36–120、6–36、6–60、60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SubversionOfStatePowerCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SubversionOfStatePowerCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第105条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-subversion-of-state-power.json`](../../../data/semantic_coverage/criminal-subversion-of-state-power.json)。
