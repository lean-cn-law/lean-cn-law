## 《体育法》第八十三条：居住社区配套体育场地设施

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十三条：新建、改建、扩建居住社区，应当按照国家有关规定，同步规划、设计、建设用于居民日常健身的配套体育场地设施。

模块 `CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`，命名空间 `CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第83条（社区配套设施） | 新建、改建、扩建居住社区 ∧ 按照国家有关规定 ∧ 同步规划、设计、建设用于居民日常健身的配套体育场地设施 → 第83条要求成立。 | `art83_residential_community_facilities_iff`, `art83_residential_community_facilities_negated_iff`, `art83_residential_community_facilities_edges` |

**未纳入本模块。** 居住社区类型、国家规定及同步规划建设要求的具体认定，均由外部规范或事实核定。

**适用说明。** 第83条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第083条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-residential-community-facilities.json`](../../../data/semantic_coverage/sports-residential-community-facilities.json)。
