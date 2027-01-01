## 《外交特权与豁免条例》第二十三条：来访外国国家元首、政府首脑、外交部长等

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二十三条：来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，享有本条例所规定的特权与豁免。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条（来访高级官员） | 来访外国国家元首、政府首脑、外交部长或同等身份官员 ∧ 享有本条例规定特权与豁免 → 第23条要求成立。 | `art23_visiting_high_officials_iff`, `art23_visiting_high_officials_negated_iff`, `art23_visiting_high_officials_edges` |

**未纳入本模块。** 来访高级官员身份及特权豁免享有的认定，均由外部事实或有权解释核定。

**适用说明。** 第23条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-visiting-officials.json`](../../../data/semantic_coverage/diplomatic-privileges-visiting-officials.json)。
