## 《英雄烈士保护法》第十三条：引导公民通过多种形式铭记事迹传承精神

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十三条规定县级以上人民政府有关部门引导公民通过瞻仰纪念设施、集体宣誓、网上祭奠等形式，铭记英雄烈士事迹，传承弘扬英雄烈士精神。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第13条（引导纪念活动） | 引导多种形式 ∧ 铭记事迹 ∧ 传承弘扬精神 → 第13条要求成立。 | `art13_guiding_commemoration_iff`, `art13_guiding_commemoration_negated_iff`, `art13_guiding_commemoration_edges` |

**未纳入本模块。** 引导形式、铭记事迹及传承弘扬精神的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第13条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GuidingCommemorationActivities.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第013条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-guiding-commemoration.json`](../../../data/semantic_coverage/heroes-martyrs-guiding-commemoration.json)。
