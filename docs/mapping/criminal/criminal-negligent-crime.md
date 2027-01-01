## 《刑法》第十五条：过失犯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十五条：应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。过失犯罪，法律有规定的才负刑事责任。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime` · 命名空间 `CnLaw.Semantics.CriminalNegligentCrime`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第15条第一款（过失犯罪的定义） | 应当预见自己的行为可能发生危害社会的结果 ∧ （因为疏忽大意而没有预见 或者 已经预见而轻信能够避免） ∧ 以致发生这种结果 → 是过失犯罪。 | `art15_negligent_crime_definition_iff`, `art15_negligent_crime_definition_negated_iff`, `art15_negligent_crime_definition_edges` |
| 第15条第二款（法律有规定的才负刑事责任） | 过失犯罪 ∧ 法律有规定 → 才负刑事责任。 | `art15_negligent_crime_liability_iff`, `art15_negligent_crime_liability_negated_iff`, `art15_negligent_crime_liability_edges` |

**未纳入本模块。** “应当预见”“疏忽大意而没有预见”“轻信能够避免”“危害社会的结果”“法律有规定”的认定，具体罪名的构成要件，均由外部规范或事实核定。

**适用说明。** 第15条第一款定义要件为“应当预见 ∧（疏忽大意 或者 过于自信）∧ 发生结果”的合取（含析取）；第二款为“过失犯罪 ∧ 法律有规定”的合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第015条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-negligent-crime.json`](../../../data/semantic_coverage/criminal-negligent-crime.json)。
