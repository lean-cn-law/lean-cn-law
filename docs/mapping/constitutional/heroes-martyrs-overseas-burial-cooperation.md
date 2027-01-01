## 《英雄烈士保护法》第十四条：英雄烈士国外安葬的祭扫与遗骸遗物史料收集合作

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十四条规定英雄烈士国外安葬时驻外外交领事机构结合驻在国情况组织祭扫，以及国家通过国际合作查找收集遗骸遗物史料并加强国外纪念设施修缮保护。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第14条第1款（国外祭扫） | 不在国外安葬 ∨ 驻外机构结合当地实际组织祭扫 → 第1款要求成立。 | `art14_overseas_tomb_sweeping_iff`, `art14_overseas_tomb_sweeping_negated_iff`, `art14_overseas_tomb_sweeping_edges` |
| 第14条第2款（国际合作） | 通过合作查找收集遗骸遗物史料 ∧ 加强国外设施修缮保护 → 第2款要求成立。 | `art14_overseas_cooperation_iff`, `art14_overseas_cooperation_negated_iff`, `art14_overseas_cooperation_edges` |

**未纳入本模块。** 国外安葬、驻外机构祭扫、遗骸遗物史料及国外纪念设施修缮保护的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第014条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-overseas-burial-cooperation.json`](../../../data/semantic_coverage/heroes-martyrs-overseas-burial-cooperation.json)。
