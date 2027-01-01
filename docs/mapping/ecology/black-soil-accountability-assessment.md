## 《黑土地保护法》第二十六条：黑土地保护责任考核

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十六条：国务院对四省区人民政府黑土地保护责任落实情况进行考核，将黑土地保护情况纳入耕地保护责任目标。

模块 `CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`，命名空间 `CnLaw.Semantics.BlackSoil.AccountabilityAssessment`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条 | 国务院对四省区黑土地保护责任落实考核 ∧ 将黑土地保护情况纳入耕地保护责任目标 两项均成立 → 第26条要求成立。 | `art26_iff`, `art26_negated_iff`, `art26_edges` |

**未纳入本模块。** 考核结果、责任落实及耕地保护责任目标具体内容的认定，由外部事实或有权解释核定。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.AccountabilityAssessment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AccountabilityAssessment.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-accountability-assessment.json`](../../../data/semantic_coverage/black-soil-accountability-assessment.json)。
