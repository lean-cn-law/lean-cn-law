## 《外交特权与豁免条例》第二十七条：国际条约与外交特权豁免协议的优先适用

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十七条分两款规定中国缔结或参加的国际条约另有规定时按条约办理（保留条款除外），以及中国与外国签订的外交特权豁免协议另有规定时按协议执行。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第27条第1款（国际条约优先） | 条约另有规定 ∧ 按照条约规定办理 ∧ 非中国声明保留条款 → 第1款要求成立。 | `art27_treaty_priority_iff`, `art27_treaty_priority_negated_iff`, `art27_treaty_priority_edges` |
| 第27条第2款（协议优先） | 外交特权与豁免协议另有规定 ∧ 按照协议规定执行 → 第2款要求成立。 | `art27_agreement_priority_iff`, `art27_agreement_priority_negated_iff`, `art27_agreement_priority_edges` |

**未纳入本模块。** 条约或协议另有规定、按照条约或协议办理执行及保留条款的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第027条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-treaty-agreement.json`](../../../data/semantic_coverage/diplomatic-privileges-treaty-agreement.json)。
