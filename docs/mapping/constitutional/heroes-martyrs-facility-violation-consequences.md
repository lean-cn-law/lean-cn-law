## 《英雄烈士保护法》第二十八条：侵占、破坏、污损纪念设施的五类法律后果

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第二十八条规定侵占、破坏、污损英雄烈士纪念设施的责令改正、民事责任、文物法处罚、治安管理处罚与刑事责任五类后果。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条（责令改正） | 未侵占破坏污损 ∨ 县级以上负责部门责令改正 → 要求成立。 | `art28_correction_order_iff`, `art28_correction_order_negated_iff`, `art28_correction_order_edges` |
| 第28条（民事责任） | 未造成损失 ∨ 依法承担民事责任 → 要求成立。 | `art28_civil_liability_iff`, `art28_civil_liability_negated_iff`, `art28_civil_liability_edges` |
| 第28条（文物法处罚） | 不属文物保护单位 ∨ 依《文物保护法》处罚 → 要求成立。 | `art28_cultural_relics_penalty_iff`, `art28_cultural_relics_penalty_negated_iff`, `art28_cultural_relics_penalty_edges` |
| 第28条（治安管理处罚） | 未构成违反治安管理行为 ∨ 公安机关依法处罚 → 要求成立。 | `art28_public_security_penalty_iff`, `art28_public_security_penalty_negated_iff`, `art28_public_security_penalty_edges` |
| 第28条（刑事责任） | 未构成犯罪 ∨ 构成犯罪时依法追究刑事责任 → 要求成立。 | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**未纳入本模块。** 五类后果对应要件及具体法律适用的认定，均由外部事实或有权解释核定。

**适用说明。** 分项条件式建模，共用第28条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-facility-violation-consequences.json`](../../../data/semantic_coverage/heroes-martyrs-facility-violation-consequences.json)。
