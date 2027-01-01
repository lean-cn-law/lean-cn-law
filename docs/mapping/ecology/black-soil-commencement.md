## 《黑土地保护法》第三十八条：施行日期

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第三十八条：本法自2022年8月1日起施行。

模块 `CnLaw.Semantics.Ecology.BlackSoil.Commencement`，命名空间 `CnLaw.Semantics.BlackSoil.Commencement`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第38条（施行日期） | 合法公历日期 ≥ 2022-08-01 → 第38条施行事实成立；合法日期早于2022-08-01 → 未施行；非法公历日期失败关闭为未定。 | `art38_iff`, `art38_negated_iff`, `art38_edges` |

**未纳入本模块。** 施行日期与施行事实的具体认定及个案适用，由外部事实或有权解释核定。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第038条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-commencement.json`](../../../data/semantic_coverage/black-soil-commencement.json)。
