## 《刑法》第三条：罪刑法定原则

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三条：法律明文规定为犯罪行为的，依照法律定罪处刑；法律没有明文规定为犯罪行为的，不得定罪处刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime` · 命名空间 `CnLaw.Semantics.CriminalLegalityPrinciple`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条（罪刑法定） | 法律明文规定为犯罪行为 → 依照法律定罪处刑；法律没有明文规定为犯罪行为 → 不得定罪处刑；两档互斥且穷尽。 | `art3_legality_tiers_iff`, `art3_legality_tiers_negated_iff`, `art3_legality_tiers_exclusive`, `art3_legality_tiers_edges` |

**未纳入本模块。** “法律明文规定”的范围、法律解释（含类推禁止）与具体罪名的构成要件，均由外部规范或事实核定。

**适用说明。** 第3条以“法律明文规定”二分定罪处刑与不得定罪处刑两档（互斥且穷尽，否定档为肯定档的否定）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegalityPrincipleCrime.lean --check-downstream`（生成 5 个候选：5 有效、0 无效；拦截 5/5，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-legality-principle.json`](../../../data/semantic_coverage/criminal-legality-principle.json)。
