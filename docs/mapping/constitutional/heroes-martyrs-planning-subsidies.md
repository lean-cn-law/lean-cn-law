## 《英雄烈士保护法》第八条：纪念设施规划保护、文物保护单位核定与中央财政补助

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第八条规定县级以上政府将纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划，加强保护管理，对重要纪念教育意义设施依法核定公布为文物保护单位；中央财政对革命老区、民族地区、边疆地区、贫困地区纪念设施修缮保护按国家规定补助。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条第1款（规划保护与文物单位） | 纳入规划 ∧ 加强保护管理 ∧ 重要设施依法核定文物保护单位 → 第1款要求成立。 | `art8_planning_iff`, `art8_planning_negated_iff`, `art8_planning_edges` |
| 第8条第2款（中央财政补助） | 不属四类地区 ∨ 中央财政按国家规定补助 → 第2款要求成立。 | `art8_subsidy_iff`, `art8_subsidy_negated_iff`, `art8_subsidy_edges` |

**未纳入本模块。** 规划、保护管理、文物单位核定及四类地区补助的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-planning-subsidies.json`](../../../data/semantic_coverage/heroes-martyrs-planning-subsidies.json)。
