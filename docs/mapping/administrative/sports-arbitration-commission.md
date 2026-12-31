## 《体育法》第九十三条：体育仲裁委员会的设立、组成与仲裁员名册

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第九十三条：国务院体育行政部门依照本法组织设立体育仲裁委员会，制定体育仲裁规则。体育仲裁委员会由体育行政部门代表、体育社会组织代表、运动员代表、教练员代表、裁判员代表以及体育、法律专家组成，其组成人数应当是单数。体育仲裁委员会应当设仲裁员名册。仲裁员具体条件由体育仲裁规则规定。

模块 `CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`，命名空间 `CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第93条第1款 | 国务院体育行政部门组织设立委员会 ∧ 制定仲裁规则 → 第93条要求成立。 | `art93_arbitration_commission_iff`, `art93_arbitration_commission_negated_iff`, `art93_arbitration_commission_edges` |
| 第93条第2、3款（supporting） | 委员会由六方代表及体育、法律专家组成 ∧ 人数单数 ∧ 设仲裁员名册 ∧ 仲裁员条件由规则规定；条号款号由定理固定。 | `art93_arbitration_commission_iff`, `art93_supporting_provisions` |

**未纳入本模块。** 设立、规则制定、委员会组成、人数单数、名册与仲裁员条件的具体认定，均由外部规范或事实核定。

**适用说明。** 第93条为六要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationCommission.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第093条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-arbitration-commission.json`](../../../data/semantic_coverage/sports-arbitration-commission.json)。
