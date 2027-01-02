## 《外交特权与豁免条例》第十九条：使馆及使馆人员携运自用枪支子弹入境

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第十九条：使馆和使馆人员携运自用的枪支、子弹入境，必须经中国政府批准，并且按中国政府的有关规定办理。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条（自用枪支子弹入境） | 使馆或使馆人员携运自用枪支子弹入境 ∧ 经中国政府批准 ∧ 按中国政府有关规定办理 → 第19条要求成立。 | `art19_firearms_and_ammunition_iff`, `art19_firearms_and_ammunition_negated_iff`, `art19_firearms_and_ammunition_edges` |

**未纳入本模块。** 自用枪支子弹、中国政府批准及有关规定办理的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第19条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-firearms-ammunition.json`](../../../data/semantic_coverage/diplomatic-privileges-firearms-ammunition.json)。
