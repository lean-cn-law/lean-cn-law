## 《刑法》第九十四条：司法工作人员的范围

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十四条：本法所称司法工作人员，是指有侦查、检察、审判、监管职责的工作人员。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalJudicialPersonnelDefinition`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第94条（司法工作人员范围） | 具有侦查、检察、审判、监管职责之一 → 属于司法工作人员。 | `art94_judicial_personnel_iff`, `art94_judicial_personnel_negated_iff`, `art94_judicial_personnel_edges` |

**未纳入本模块。** “侦查职责”“检察职责”“审判职责”“监管职责”的认定，具体人员身份与职责的事实判断，第93条国家工作人员范围，均由外部规范或事实核定。

**适用说明。** 第94条司法工作人员为四类职责择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第094条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-judicial-personnel-definition.json`](../../../data/semantic_coverage/criminal-judicial-personnel-definition.json)。
