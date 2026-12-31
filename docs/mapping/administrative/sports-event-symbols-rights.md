## 《体育法》第五十二条：体育赛事标志保护与现场信息采集传播限制

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十二条：在中国境内举办的体育赛事，其名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。未经体育赛事活动组织者等相关权利人许可，不得以营利为目的采集或者传播体育赛事活动现场图片、音视频等信息。

模块 `CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`，命名空间 `CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第52条第1款 | 赛事名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护 → 第52条要求成立。 | `art52_sports_event_symbols_rights_iff`, `art52_sports_event_symbols_rights_negated_iff`, `art52_sports_event_symbols_rights_edges` |
| 第52条第2款（supporting） | 未经组织者等相关权利人许可不得以营利为目的采集或传播现场图片、音视频等信息；条号款号由定理固定。 | `art52_sports_event_symbols_rights_iff`, `art52_supporting_provision` |

**未纳入本模块。** 标志保护规定与现场信息采集传播限制的具体认定，均由外部规范或事实核定。

**适用说明。** 第52条为两要件合取；“不得”作为“不存在未经许可的营利性采集传播行为”的事实入参。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第052条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-event-symbols-rights.json`](../../../data/semantic_coverage/sports-event-symbols-rights.json)。
