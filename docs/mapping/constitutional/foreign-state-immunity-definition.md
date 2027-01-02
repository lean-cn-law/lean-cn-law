## 《外国国家豁免法》第二条：外国国家的定义

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第二条：本法所称的外国国家包括：（一）外国主权国家；（二）外国主权国家的国家机关或者组成部分；（三）外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。

模块 `CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条（定义） | 外国主权国家 ∨ 其国家机关或组成部分 ∨ 其授权行使主权权力且基于授权从事活动的组织或个人 → 属于本法所称外国国家。 | `art2_foreign_state_definition_iff`, `art2_foreign_state_definition_negated_iff`, `art2_foreign_state_definition_edges` |

**未纳入本模块。** 三项外延的具体认定，均由外部规范或事实核定。

**适用说明。** 第2条为三项择一的析取定义。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-definition.json`](../../../data/semantic_coverage/foreign-state-immunity-definition.json)。
