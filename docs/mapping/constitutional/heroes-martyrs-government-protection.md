## 《英雄烈士保护法》第四条：各级人民政府、有关部门及军队的保护职责与经费预算

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第四条规定各级政府加强保护并纳入精神文明建设，县级以上部门依法履职，军队有关部门按规定做好保护工作，县级以上政府将保护经费列入预算。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第1款（政府保护与精神文明） | 加强保护 ∧ 宣传弘扬纳入精神文明建设 → 第1款要求成立。 | `art4_government_protection_iff`, `art4_government_protection_negated_iff`, `art4_government_protection_edges` |
| 第4条第2款（部门职责） | 县级以上负责部门和有关部门依法履职 → 第2款要求成立。 | `art4_department_duties_iff`, `art4_department_duties_negated_iff`, `art4_department_duties_edges` |
| 第4条第3款（军队职责） | 军队有关部门按规定做好保护工作 → 第3款要求成立。 | `art4_military_duties_iff`, `art4_military_duties_negated_iff`, `art4_military_duties_edges` |
| 第4条第4款（经费预算） | 县级以上政府将保护经费列入本级预算 → 第4款要求成立。 | `art4_budget_iff`, `art4_budget_negated_iff`, `art4_budget_edges` |

**未纳入本模块。** 各级政府保护职责、部门职责、军队规定及预算经费的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-government-protection.json`](../../../data/semantic_coverage/heroes-martyrs-government-protection.json)。
