## 《外交特权与豁免条例》第二十九条：施行日期

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十九条：本条例自公布之日起施行。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条（施行日期） | 施行日期为公布之日（1986-09-05）∧ 本条例自公布之日起施行 → 第29条要求成立。 | `art29_commencement_iff`, `art29_commencement_negated_iff`, `art29_commencement_edges` |

**未纳入本模块。** 公布日期与施行事实的具体认定，均由外部事实或有权解释核定；公布日期按本条例源数据 edition/effective 字段。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Commencement.lean --check-downstream`（生成 15 个候选：15 有效、0 无效；拦截 15/15，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-commencement.json`](../../../data/semantic_coverage/diplomatic-privileges-commencement.json)。
