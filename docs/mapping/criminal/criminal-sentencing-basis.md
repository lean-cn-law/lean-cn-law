## 《刑法》第六十一条：量刑的根据

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十一条：对于犯罪分子决定刑罚的时候，应当根据犯罪的事实、犯罪的性质、情节和对于社会的危害程度，依照本法的有关规定判处。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime` · 命名空间 `CnLaw.Semantics.CriminalSentencingBasis`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第61条（量刑根据） | 决定刑罚时根据犯罪的事实 ∧ 犯罪的性质 ∧ 情节 ∧ 对于社会的危害程度 → 第61条量刑根据的要求获得满足。 | `art61_sentencing_basis_iff`, `art61_sentencing_basis_negated_iff`, `art61_sentencing_basis_edges` |

**未纳入本模块。** “犯罪的事实”“犯罪的性质”“情节”“对于社会的危害程度”的认定，“依照本法的有关规定”的具体条文适用，均由外部规范或事实核定。

**适用说明。** 第61条量刑根据要件为四要素合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第061条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-sentencing-basis.json`](../../../data/semantic_coverage/criminal-sentencing-basis.json)。
