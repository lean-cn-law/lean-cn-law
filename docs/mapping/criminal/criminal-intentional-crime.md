## 《刑法》第十四条：故意犯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十四条：明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。故意犯罪，应当负刑事责任。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime` · 命名空间 `CnLaw.Semantics.CriminalIntentionalCrime`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条第一款（故意犯罪的定义） | 明知自己的行为会发生危害社会的结果 ∧ 希望或者放任这种结果发生 ∧ 因而构成犯罪 → 是故意犯罪。 | `art14_intentional_crime_definition_iff`, `art14_intentional_crime_definition_negated_iff`, `art14_intentional_crime_definition_edges` |
| 第14条第二款（故意犯罪应当负刑事责任） | 故意犯罪 → 应当负刑事责任。 | `art14_intentional_crime_liability_iff`, `art14_intentional_crime_liability_negated_iff`, `art14_intentional_crime_liability_edges` |

**未纳入本模块。** “明知”“希望或者放任”“危害社会的结果”“因而构成犯罪”的认定，第13条犯罪定义与具体罪名的构成要件，均由外部规范或事实核定。

**适用说明。** 第14条第一款定义要件为三要件合取；第二款为单要件适用条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-intentional-crime.json`](../../../data/semantic_coverage/criminal-intentional-crime.json)。
