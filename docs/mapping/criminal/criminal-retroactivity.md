## 《刑法》第十二条：刑法溯及力（从旧兼从轻）

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十二条：中华人民共和国成立以后本法施行以前的行为，如果当时的法律不认为是犯罪的，适用当时的法律；如果当时的法律认为是犯罪的，依照本法总则第四章第八节的规定应当追诉的，按照当时的法律追究刑事责任，但是如果本法不认为是犯罪或者处刑较轻的，适用本法。本法施行以前，依照当时的法律已经作出的生效判决，继续有效。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime` · 命名空间 `CnLaw.Semantics.CriminalRetroactivity`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条第一款第一句（旧法不认为犯罪） | 中华人民共和国成立以后本法施行以前的行为 ∧ 当时的法律不认为是犯罪 → 适用当时的法律。 | `art12_old_law_not_crime_iff`, `art12_old_law_not_crime_negated_iff`, `art12_old_law_not_crime_edges` |
| 第12条第一款第二句（从旧兼从轻） | 行为发生于中华人民共和国成立以后本法施行以前 ∧ 当时的法律认为是犯罪 ∧ 依照本法总则第四章第八节的规定应当追诉 ∧ 本法不认为是犯罪或者处刑较轻 → 适用本法；否则 → 按照当时的法律追究刑事责任；两档互斥。 | `art12_old_law_crime_tiers_iff`, `art12_old_law_crime_tiers_negated_iff`, `art12_old_law_crime_tiers_exclusive`, `art12_old_law_crime_tiers_edges` |
| 第12条第二款（已生效判决继续有效） | 本法施行以前，依照当时的法律已经作出的生效判决 → 继续有效。 | `art12_effective_judgment_iff`, `art12_effective_judgment_negated_iff`, `art12_effective_judgment_edges` |

**未纳入本模块。** “当时的法律”“依照本法总则第四章第八节的规定应当追诉”“处刑较轻”“生效判决”的认定，均由外部规范或事实核定。

**适用说明。** 第12条第一款第一种情形为二要件合取；第二种情形按“本法不认为是犯罪或者处刑较轻”分两档（适用本法/按照当时的法律追究，互斥）；第二款为单要件适用条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retroactivity.json`](../../../data/semantic_coverage/criminal-retroactivity.json)。
