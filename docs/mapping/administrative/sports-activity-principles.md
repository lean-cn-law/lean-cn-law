## 《体育法》第九条：开展和参加体育活动的原则

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第九条：开展和参加体育活动，应当遵循依法合规、诚实守信、尊重科学、因地制宜、勤俭节约、保障安全的原则。

模块 `CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`，命名空间 `CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第9条（活动原则） | 开展和参加体育活动 ∧ 依法合规 ∧ 诚实守信 ∧ 尊重科学 ∧ 因地制宜 ∧ 勤俭节约 ∧ 保障安全 → 第9条要求成立。 | `art9_activity_principles_iff`, `art9_activity_principles_negated_iff`, `art9_activity_principles_edges` |

**未纳入本模块。** 开展和参加体育活动及六项原则的具体认定，均由外部规范或事实核定。

**适用说明。** 第9条为七要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ActivityPrinciples`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ActivityPrinciples.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第009条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-activity-principles.json`](../../../data/semantic_coverage/sports-activity-principles.json)。
