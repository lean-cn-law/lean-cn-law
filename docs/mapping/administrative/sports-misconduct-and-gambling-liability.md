## 《体育法》第一百一十二条：违规舞弊责任与赛事赌博查处

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百一十二条：运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。利用体育赛事从事赌博活动的，由公安机关依法查处。

模块 `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`，命名空间 `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第112条第1款（处理与名单） | 运动员、教练员、裁判员违反本法规定 ∧ 有违规舞弊行为 ∧ 体育组织依规处理 ∧ 情节严重社会影响恶劣纳入限制禁止名单 → 第112条第1款要求成立。 | `art112_misconduct_liability_iff`, `art112_misconduct_liability_negated_iff`, `art112_misconduct_liability_edges` |
| 第112条第1款（违法所得与罚款） | 有违法所得的，没收违法所得，并处一万元以上十万元以下罚款；按分精确检验区间 1000000–10000000 分（含两端）。 | `art112_penalty_iff` |
| 第112条第2款（赛事赌博） | 利用体育赛事从事赌博活动 ∧ 由公安机关依法查处 → 第112条第2款要求成立。 | `art112_gambling_liability_iff`, `art112_gambling_liability_negated_iff`, `art112_gambling_liability_edges` |

**未纳入本模块。** 违规舞弊、情节严重、违法所得及公安机关查处的具体认定，均由外部规范或事实核定。

**适用说明。** 第112条分两款核验：第1款为四要件合取加违法所得没收与罚款条件；第2款为两要件合取。两处主模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第112条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-misconduct-and-gambling-liability.json`](../../../data/semantic_coverage/sports-misconduct-and-gambling-liability.json)。
