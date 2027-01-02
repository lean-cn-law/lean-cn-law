## 《英雄烈士保护法》第二十九条：部门及工作人员渎职的处分与刑事责任

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第二十九条规定县级以上人民政府有关部门及其工作人员滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪依法追究刑事责任。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条（三类渎职行为） | 滥用职权、玩忽职守、徇私舞弊任一成立 → 行为成立。 | `art29_misconduct_iff`, `art29_misconduct_negated_iff`, `art29_misconduct_edges` |
| 第29条（处分） | 无渎职行为 ∨ 依法给予处分 → 处分要求成立。 | `art29_disciplinary_action_iff`, `art29_disciplinary_action_negated_iff`, `art29_disciplinary_action_edges` |
| 第29条（刑事责任） | 未构成犯罪 ∨ 构成犯罪时依法追究刑事责任 → 刑事责任要求成立。 | `art29_criminal_liability_iff`, `art29_criminal_liability_negated_iff`, `art29_criminal_liability_edges` |

**未纳入本模块。** 三类渎职行为、处分及犯罪构成的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分行为、处分、刑事责任建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-official-misconduct-discipline.json`](../../../data/semantic_coverage/heroes-martyrs-official-misconduct-discipline.json)。
