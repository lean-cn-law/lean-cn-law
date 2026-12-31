## 《领海及毗连区法》第十一条：科研海洋作业活动的批准与处理

《中华人民共和国领海及毗连区法》（cn_02_022，1992-02-25 通过并施行）第十一条：任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`，命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`。与既有 `TerritorialSea` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条第1款 | 国际组织外国组织或个人 ∧ 在中国领海内进行科研海洋作业等活动 ∧ 经批准 ∧ 遵守中国法律法规 → 第11条第1款要求成立。 | `art11_research_activities_iff`, `art11_research_activities_negated_iff`, `art11_research_activities_edges` |
| 第11条第2款 | 违反前款规定 ∧ 非法进入中国领海进行科研海洋作业等活动 ∧ 由中国有关机关依法处理 → 第11条第2款要求成立。 | `art11_illegal_research_handling_iff`, `art11_illegal_research_handling_negated_iff`, `art11_illegal_research_handling_edges` |

**未纳入本模块。** 主体、活动、批准与遵守法律法规、依法处理的认定，均由外部规范或事实核定。

**适用说明。** 第11条分两款核验，均为合取要件。两处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_022/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/territorial-sea-research-operations.json`](../../../data/semantic_coverage/territorial-sea-research-operations.json)。
