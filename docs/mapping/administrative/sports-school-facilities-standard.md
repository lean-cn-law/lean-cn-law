## 《体育法》第三十二条：学校体育场地设施配置与保护

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第三十二条：学校应当按照国家有关标准配置体育场地、设施和器材，并定期进行检查、维护，适时予以更新。学校体育场地必须保障体育活动需要，不得随意占用或者挪作他用。

模块 `CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`，命名空间 `CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条第1款 | 按国家标准配置场地设施器材 ∧ 定期检查维护更新 → 第32条要求成立。 | `art32_school_facilities_standard_iff`, `art32_school_facilities_standard_negated_iff`, `art32_school_facilities_standard_edges` |
| 第32条第2款（supporting） | 场地保障体育活动需要 ∧ 不得随意占用或挪作他用；条号款号由定理固定。 | `art32_school_facilities_standard_iff`, `art32_supporting_provision` |

**未纳入本模块。** 国家标准、检查维护更新、场地保障与禁止占用的具体认定，均由外部规范或事实核定。

**适用说明。** 第32条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-school-facilities-standard.json`](../../../data/semantic_coverage/sports-school-facilities-standard.json)。
