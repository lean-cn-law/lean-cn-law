## 《体育法》第九十一条：体育仲裁制度

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第九十一条：国家建立体育仲裁制度，及时、公正解决体育纠纷，保护当事人的合法权益。体育仲裁依法独立进行，不受行政机关、社会组织和个人的干涉。

模块 `CnLaw.Semantics.Administrative.Sports.SportsArbitration`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsArbitration`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第91条第1款 | 建立体育仲裁制度 ∧ 及时公正解决体育纠纷 ∧ 保护当事人合法权益 → 第91条要求成立。 | `art91_sports_arbitration_iff`, `art91_sports_arbitration_negated_iff`, `art91_sports_arbitration_edges` |
| 第91条第2款（supporting） | 体育仲裁依法独立进行 ∧ 不受行政机关、社会组织和个人的干涉；条号款号由定理固定。 | `art91_sports_arbitration_iff`, `art91_supporting_provision` |

**未纳入本模块。** 仲裁制度、纠纷解决、权益保护与仲裁独立性的具体认定，均由外部规范或事实核定。

**适用说明。** 第91条为五要件合取；“不受干涉”作为无干涉的事实入参。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsArbitration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsArbitration.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第091条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-arbitration.json`](../../../data/semantic_coverage/sports-arbitration.json)。
