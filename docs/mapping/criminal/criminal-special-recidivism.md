## 《刑法》第六十六条：特别累犯

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十六条：危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪的犯罪分子，在刑罚执行完毕或者赦免以后，在任何时候再犯上述任一类罪的，都以累犯论处。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime` · 命名空间 `CnLaw.Semantics.CriminalSpecialRecidivism`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第66条（特别累犯） | 前罪属于危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪 ∧ 在刑罚执行完毕或者赦免以后 ∧ 在任何时候再犯上述任一类罪 → 以累犯论处。 | `art66_special_recidivism_iff`, `art66_special_recidivism_negated_iff`, `art66_special_recidivism_edges` |

**未纳入本模块。** “危害国家安全犯罪、恐怖活动犯罪、黑社会性质的组织犯罪”“刑罚执行完毕或者赦免”“再犯上述任一类罪”的认定，第65条一般累犯、第67条自首、第68条立功，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第66条构成要件为三要件合取，“在任何时候”表示本条不设时间限制（与第65条一般累犯五年以内的时间限制不同）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第066条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-special-recidivism.json`](../../../data/semantic_coverage/criminal-special-recidivism.json)。
