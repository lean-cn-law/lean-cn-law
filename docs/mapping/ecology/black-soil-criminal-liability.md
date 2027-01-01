## 《黑土地保护法》第三十六条：构成犯罪追究刑事责任

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第三十六条：违反本法规定，构成犯罪的，依法追究刑事责任。

模块 `CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`，命名空间 `CnLaw.Semantics.BlackSoil.CriminalLiability`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条 | 违反本法规定 ∧ 构成犯罪时，依法追究刑事责任；任一前提不成立视为未触发。 | `art36_iff`, `art36_negated_iff`, `art36_edges` |

**未纳入本模块。** 违反本法、犯罪构成及刑事责任的具体认定，由外部事实或有权解释核定。

**适用说明。** 采用强克莱尼条件规范模型 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.CriminalLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CriminalLiability.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-criminal-liability.json`](../../../data/semantic_coverage/black-soil-criminal-liability.json)。
