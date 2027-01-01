## 《黑土地保护法》第八条：黑土地保护标准的制定和完善

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第八条：国务院标准化主管部门和农业农村、自然资源、水行政等主管部门按照职责分工，制定和完善黑土地质量和其他保护标准。

模块 `CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`，命名空间 `CnLaw.Semantics.BlackSoil.ProtectionStandards`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条 | 按职责分工 ∧ 制定完善黑土地质量标准 ∧ 制定完善其他保护标准 三项全部成立 → 第8条要求成立。 | `art8_iff`, `art8_negated_iff`, `art8_edges` |

**未纳入本模块。** 职责分工、标准内容与制定完善行为的具体认定，由外部事实或有权解释核定；国务院标准化主管部门和农业农村、自然资源、水行政等主管部门为责任主体，不另作主体类型门控。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.ProtectionStandards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ProtectionStandards.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-standards.json`](../../../data/semantic_coverage/black-soil-standards.json)。
