## 《体育法》第九十四条：体育仲裁庭制

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第九十四条：体育仲裁委员会裁决体育纠纷实行仲裁庭制。仲裁庭组成人数应当是单数，具体组成办法由体育仲裁规则规定。

模块 `CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal`，命名空间 `CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第94条（仲裁庭制） | 实行仲裁庭制 ∧ 组成人数为单数 ∧ 具体组成办法由体育仲裁规则规定 → 第94条要求成立。 | `art94_arbitration_tribunal_iff`, `art94_arbitration_tribunal_negated_iff`, `art94_arbitration_tribunal_edges` |

**未纳入本模块。** 仲裁庭制、人数单数与组成办法的具体认定，均由外部规范或事实核定。

**适用说明。** 第94条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第094条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-arbitration-tribunal.json`](../../../data/semantic_coverage/sports-arbitration-tribunal.json)。
