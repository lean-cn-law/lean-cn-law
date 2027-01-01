## 《英雄烈士保护法》第十二条：英雄烈士祭扫制度礼仪规范与遗属祭扫便利

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十二条规定国家建立健全英雄烈士祭扫制度和礼仪规范，引导公民庄严有序开展祭扫；县级以上政府有关部门为遗属祭扫提供便利。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条第1款（祭扫制度与礼仪） | 建立健全制度规范 ∧ 引导庄严有序祭扫 → 第1款要求成立。 | `art12_tomb_sweeping_system_iff`, `art12_tomb_sweeping_system_negated_iff`, `art12_tomb_sweeping_system_edges` |
| 第12条第2款（遗属便利） | 县级以上有关部门为遗属祭扫提供便利 → 第2款要求成立。 | `art12_survivor_convenience_iff`, `art12_survivor_convenience_negated_iff`, `art12_survivor_convenience_edges` |

**未纳入本模块。** 祭扫制度礼仪、引导公民祭扫及遗属便利的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-tomb-sweeping.json`](../../../data/semantic_coverage/heroes-martyrs-tomb-sweeping.json)。
