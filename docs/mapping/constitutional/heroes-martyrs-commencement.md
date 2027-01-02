## 《英雄烈士保护法》第三十条：施行日期

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第三十条：本法自2018年5月1日起施行。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条（施行日期） | 施行日期为2018-05-01 ∧ 本法自2018年5月1日起施行 → 第30条要求成立。 | `art30_commencement_iff`, `art30_commencement_negated_iff`, `art30_commencement_edges` |

**未纳入本模块。** 施行日期与施行事实的具体认定，均由外部事实或有权解释核定；施行日期按第三十条原文及源数据 effective 字段（2018-05-01）。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-commencement.json`](../../../data/semantic_coverage/heroes-martyrs-commencement.json)。
