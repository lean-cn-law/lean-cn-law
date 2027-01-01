## 《环境保护税法》第二十九条：施行日期

《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行，合并版条文保留原施行日期条款）第二十九条：本法自2018年1月1日起施行。

模块 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`，命名空间 `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`。与既有 `EnvironmentalTaxDischarge` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条（施行日期） | 合法公历日期 ≥ 2018-01-01 → 第29条施行事实成立；合法日期早于2018-01-01 → 未施行；非法公历日期失败关闭为未定。 | `art29_iff`, `art29_negated_iff`, `art29_edges` |

**未纳入本模块。** 施行日期与施行事实的具体认定、2025-10-28 第二次修正版施行与个案适用，由外部事实或有权解释核定。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。本条原文施行日为 2018-01-01，2025-10-28 第二次修正版施行不改变本条原施行日文字。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCommencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCommencement.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_049/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/environmental-tax-commencement.json`](../../../data/semantic_coverage/environmental-tax-commencement.json)。
