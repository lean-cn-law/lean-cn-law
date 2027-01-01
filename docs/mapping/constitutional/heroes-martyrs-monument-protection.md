## 《英雄烈士保护法》第七条：英雄烈士纪念设施与人民英雄纪念碑的法律保护

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第七条规定国家建立并保护英雄烈士纪念设施、人民英雄纪念碑的象征与永久纪念设施地位，以及人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条第1款（纪念设施） | 国家建立保护纪念设施 ∧ 纪念缅怀英雄烈士 → 第1款要求成立。 | `art7_memorial_facilities_iff`, `art7_memorial_facilities_negated_iff`, `art7_memorial_facilities_edges` |
| 第7条第2款（人民英雄纪念碑地位） | 是民族精神象征 ∧ 是永久性纪念设施 → 第2款要求成立。 | `art7_monument_status_iff`, `art7_monument_status_negated_iff`, `art7_monument_status_edges` |
| 第7条第3款（法律保护） | 纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护 → 第3款要求成立。 | `art7_monument_legal_protection_iff`, `art7_monument_legal_protection_negated_iff`, `art7_monument_legal_protection_edges` |

**未纳入本模块。** 纪念设施、纪念碑象征地位及法律保护范围的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-monument-protection.json`](../../../data/semantic_coverage/heroes-martyrs-monument-protection.json)。
