## 《体育法》第五十一条：公平竞争、体育道德与禁止赌博

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十一条：体育赛事实行公平竞争的原则。体育赛事活动组织者和运动员、教练员、裁判员应当遵守体育道德和体育赛事规则，不得弄虚作假、营私舞弊。严禁任何组织和个人利用体育赛事从事赌博活动。

模块 `CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`，命名空间 `CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第51条第1款 | 体育赛事实行公平竞争原则 → 第51条要求成立。 | `art51_fair_competition_anti_gambling_iff`, `art51_fair_competition_anti_gambling_negated_iff`, `art51_fair_competition_anti_gambling_edges` |
| 第51条第2、3款（supporting） | 组织者与运动员、教练员、裁判员遵守体育道德和赛事规则、不弄虚作假营私舞弊 ∧ 严禁利用体育赛事从事赌博；条号款号由定理固定。 | `art51_fair_competition_anti_gambling_iff`, `art51_supporting_provisions` |

**未纳入本模块。** 公平竞争、体育道德与赛事规则、弄虚作假和赌博的具体认定，均由外部规范或事实核定。

**适用说明。** 第51条为四要件合取；“不得”“严禁”分别作为“不实施”与“禁止发生”的事实入参。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第051条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-fair-competition-anti-gambling.json`](../../../data/semantic_coverage/sports-fair-competition-anti-gambling.json)。
