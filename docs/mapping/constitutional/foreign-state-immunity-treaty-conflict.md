## 《外国国家豁免法》第二十二条：国际条约与本法不同规定的适用

《中华人民共和国外国国家豁免法》（cn_02_052，2023-09-01 通过，2024-01-01 施行）第二十二条：中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。

模块 `CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`。与既有 `Immunity` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第22条（条约冲突） | 条约同本法有不同规定 ∧ 适用条约规定 ∧ 不属于中国声明保留条款 → 第22条要求成立。 | `art22_treaty_conflict_rules_iff`, `art22_treaty_conflict_rules_negated_iff`, `art22_treaty_conflict_rules_edges` |

**未纳入本模块。** 条约不同规定、条约适用与声明保留除外情形的具体认定，均由外部规范或事实核定。

**适用说明。** 第22条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_052/articles/第022条.md`；全国覆盖登记见 [`data/semantic_coverage/foreign-state-immunity-treaty-conflict.json`](../../../data/semantic_coverage/foreign-state-immunity-treaty-conflict.json)。
