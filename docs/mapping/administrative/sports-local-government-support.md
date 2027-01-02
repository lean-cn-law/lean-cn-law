## 《体育法》第二十条：地方人民政府支持全民健身活动

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第二十条：地方各级人民政府和有关部门应当为全民健身活动提供必要的条件，支持、保障全民健身活动的开展。

模块 `CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`，命名空间 `CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条（地方支持义务） | 地方各级人民政府和有关部门 ∧ 为全民健身活动提供必要的条件 ∧ 支持、保障全民健身活动的开展 → 第20条要求成立。 | `art20_local_government_support_iff`, `art20_local_government_support_negated_iff`, `art20_local_government_support_edges` |

**未纳入本模块。** “必要的条件”“支持、保障”的具体认定，均由外部规范或事实核定。

**适用说明。** 第20条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-local-government-support.json`](../../../data/semantic_coverage/sports-local-government-support.json)。
