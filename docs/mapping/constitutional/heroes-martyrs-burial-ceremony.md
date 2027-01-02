## 《英雄烈士保护法》第十一条：安葬英雄烈士的送迎、安葬仪式

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十一条规定安葬英雄烈士时，县级以上人民政府、军队有关部门应当举行庄严、肃穆、文明、节俭的送迎、安葬仪式。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条（送迎安葬仪式） | 举行送迎安葬仪式 ∧ 仪式庄严肃穆文明节俭 → 第11条要求成立。 | `art11_burial_ceremony_iff`, `art11_burial_ceremony_negated_iff`, `art11_burial_ceremony_edges` |

**未纳入本模块。** 仪式主体、仪式及庄严肃穆文明节俭的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第11条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-burial-ceremony.json`](../../../data/semantic_coverage/heroes-martyrs-burial-ceremony.json)。
