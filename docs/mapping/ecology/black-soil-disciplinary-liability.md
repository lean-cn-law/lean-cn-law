## 《黑土地保护法》第二十九条：违反本法的行政处分分级

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十九条规定国务院有关部门、县级以上地方人民政府及其有关部门有截留挪用资金、未及时查处破坏行为或其他不履职导致资源生态破坏行为之一的，对直接负责的主管人员和其他直接责任人员按情节给予警告、记过、记大过（一般）、降级、撤职（较重）或开除（严重）处分。

模块 `CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`，命名空间 `CnLaw.Semantics.BlackSoil.DisciplinaryLiability`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条（一般处分） | 实施列举行为之一 ∧ 情节一般时，须给予警告、记过或记大过处分；任一前提不成立视为未触发。 | `art29_ordinary_iff`, `art29_ordinary_negated_iff`, `art29_ordinary_edges` |
| 第29条（情节较重） | 实施列举行为之一 ∧ 情节较重时，须给予降级或撤职处分；任一前提不成立视为未触发。 | `art29_relatively_serious_iff`, `art29_relatively_serious_negated_iff`, `art29_relatively_serious_edges` |
| 第29条（情节严重） | 实施列举行为之一 ∧ 情节严重时，须给予开除处分；任一前提不成立视为未触发。 | `art29_serious_iff`, `art29_serious_negated_iff`, `art29_serious_edges` |

**未纳入本模块。** 三类列举行为、情节轻重、处分档次及责任人员的具体认定，由外部事实或有权解释核定；三个处分档次按独立情节事实建模，不另设互斥不等式。

**适用说明。** 采用强克莱尼条件规范 `condition.not.or consequence`；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-disciplinary-liability.json`](../../../data/semantic_coverage/black-soil-disciplinary-liability.json)。
