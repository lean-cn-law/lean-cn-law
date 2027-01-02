## 《英雄烈士保护法》第一条：立法目的

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第一条规定五项目的：加强对英雄烈士的保护、维护社会公共利益、传承和弘扬英雄烈士精神爱国主义精神、培育和践行社会主义核心价值观、激发实现中华民族伟大复兴中国梦的强大精神力量。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（五项目的） | 加强保护 ∧ 维护公共利益 ∧ 传承弘扬精神 ∧ 培育核心价值观 ∧ 激发精神力量 → 第1条目的要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 五项目的的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为五项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean --check-downstream`（生成 17 个候选：17 有效、0 无效；拦截 17/17，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-purpose.json`](../../../data/semantic_coverage/heroes-martyrs-purpose.json)。
