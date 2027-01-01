## 《黑土地保护法》第二十八条：向本级人大或其常委会报告并接受监督

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十八条：县级以上人民政府应当向本级人民代表大会或者其常务委员会报告黑土地保护情况，依法接受监督。

模块 `CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`，命名空间 `CnLaw.Semantics.BlackSoil.ReportingAndSupervision`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条 | 向本级人大或其常委会报告黑土地保护情况 ∧ 依法接受监督 两项均成立 → 第28条要求成立。 | `art28_iff`, `art28_negated_iff`, `art28_edges` |

**未纳入本模块。** 报告内容、报告形式及监督程序的具体认定，由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.ReportingAndSupervision`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ReportingAndSupervision.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-reporting-supervision.json`](../../../data/semantic_coverage/black-soil-reporting-supervision.json)。
