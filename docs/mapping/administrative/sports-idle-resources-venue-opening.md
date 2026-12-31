## 《体育法》第八十六条：闲置资源建设体育场地设施与单位设施开放

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十六条：国家鼓励充分、合理利用旧厂房、仓库、老旧商业设施等闲置资源建设用于公民日常健身的体育场地设施，鼓励和支持机关、学校、企业事业单位的体育场地设施向公众开放。

模块 `CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`，命名空间 `CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第86条（闲置资源与开放） | 鼓励充分合理利用旧厂房、仓库、老旧商业设施等闲置资源建设健身体育场地设施 ∧ 鼓励和支持机关、学校、企业事业单位场地设施向公众开放 → 第86条要求成立。 | `art86_idle_resources_venue_opening_iff`, `art86_idle_resources_venue_opening_negated_iff`, `art86_idle_resources_venue_opening_edges` |

**未纳入本模块。** 闲置资源范围与单位场地开放的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第86条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第086条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-idle-resources-venue-opening.json`](../../../data/semantic_coverage/sports-idle-resources-venue-opening.json)。
