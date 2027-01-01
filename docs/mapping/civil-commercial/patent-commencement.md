## 《专利法》第八十二条：施行日期

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行，合并版条文保留原施行日期条款）第八十二条：本法自1985年4月1日起施行。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第82条（施行日期） | 合法公历日期 ≥ 1985-04-01 → 第82条施行事实成立；合法日期早于1985-04-01 → 未施行；非法公历日期失败关闭为未定。 | `art82_iff`, `art82_negated_iff`, `art82_edges` |

**未纳入本模块。** 施行日期与施行事实的具体认定、2020-10-17 修正版（2021-06-01 施行）与个案适用，由外部事实或有权解释核定。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。本条原文施行日为 1985-04-01，2020-10-17 修正版施行不改变本条原施行日文字。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCommencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentCommencement.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第082条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-commencement.json`](../../../data/semantic_coverage/patent-commencement.json)。
