## 《刑法》第一百零二条：背叛国家罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零二条：勾结外国，危害中华人民共和国的主权、领土完整和安全的，处无期徒刑或者十年以上有期徒刑。与境外机构、组织、个人相勾结，犯前款罪的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime` · 命名空间 `CnLaw.Semantics.CriminalTreasonColludingForeignState`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第102条第一款（构成要件） | 勾结外国 ∧ 危害中华人民共和国的主权、领土完整和安全 → 构成要件成立。 | `art102_elements_iff`, `art102_elements_negated_iff`, `art102_elements_edges` |
| 第102条有期徒刑幅度 | 十年以上有期徒刑依第45条上限十五年为 120 至 180 个月（第99条“以上”包括本数）；无期徒刑不在本模型。 | `art102_fixed_term_bounds_iff`, `art102_fixed_term_bounds_negated_iff`, `art102_fixed_term_bounds_edges` |
| 第102条第二款（构成要件） | 与境外机构、组织、个人相勾结 ∧ 犯前款罪 → 依照前款的规定处罚。 | `art102_paragraph_two_elements_iff`, `art102_paragraph_two_elements_negated_iff`, `art102_paragraph_two_elements_edges` |

**未纳入本模块。** “勾结外国”“与境外机构、组织、个人相勾结”“危害主权、领土完整和安全”的认定，无期徒刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第102条第一款构成要件为二要件合取，法定刑为无期徒刑或者十年以上有期徒刑（本模型只核十年以上有期徒刑 120–180 个月）；第二款构成要件为“与境外机构、组织、个人相勾结 ∧ 犯前款罪”，依前款处罚。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第102条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-treason-colluding-foreign-state.json`](../../../data/semantic_coverage/criminal-treason-colluding-foreign-state.json)。
