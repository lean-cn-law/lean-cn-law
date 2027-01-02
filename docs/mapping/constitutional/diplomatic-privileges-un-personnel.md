## 《外交特权与豁免条例》第二十四条：联合国及其专门机构会议代表与人员的待遇

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十四条规定来华参加联合国及其专门机构国际会议的外国代表、临时来华联合国官员专家及驻华代表机构人员的待遇，按中国已加入的国际公约和有关协议办理。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（联合国人员待遇） | 属于第24条列举人员范围 ∧ 待遇按中国已加入国际公约和有关协议办理 → 第24条要求成立。 | `art24_un_meetings_and_personnel_iff`, `art24_un_meetings_and_personnel_negated_iff`, `art24_un_meetings_and_personnel_edges` |

**未纳入本模块。** 联合国人员范围、有关国际公约及协议适用的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第24条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-un-personnel.json`](../../../data/semantic_coverage/diplomatic-privileges-un-personnel.json)。
