## 《英雄烈士保护法》第十六条：遗物史料收集保护陈列与研究编纂宣传及革命老区资源

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十六条规定各级政府、军队有关部门加强遗物史料收集保护陈列展示并组织研究编纂宣传，以及鼓励支持革命老区发挥资源优势开展研究宣传教育。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条第1款（遗物史料工作） | 加强收集保护陈列展示 ∧ 组织研究编纂宣传 → 第1款要求成立。 | `art16_relics_and_materials_iff`, `art16_relics_and_materials_negated_iff`, `art16_relics_and_materials_edges` |
| 第16条第2款（革命老区资源） | 鼓励支持老区发挥资源优势 ∧ 开展研究宣传教育 → 第2款要求成立。 | `art16_old_revolutionary_area_iff`, `art16_old_revolutionary_area_negated_iff`, `art16_old_revolutionary_area_edges` |

**未纳入本模块。** 遗物史料工作、革命老区资源及研究宣传教育的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.RelicsHistoricalMaterialsAndOldAreas`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/RelicsHistoricalMaterialsAndOldAreas.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-relics-materials-old-areas.json`](../../../data/semantic_coverage/heroes-martyrs-relics-materials-old-areas.json)。
