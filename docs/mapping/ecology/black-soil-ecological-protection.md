## 《黑土地保护法》第十五条：黑土地生态保护与周边环境修复

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第十五条：县级以上人民政府应当加强黑土地生态保护和黑土地周边林地、草原、湿地的保护修复，推动荒山荒坡治理，提升自然生态系统涵养水源、保持水土、防风固沙、维护生物多样性等生态功能，维持有利于黑土地保护的自然生态环境。

模块 `CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`，命名空间 `CnLaw.Semantics.BlackSoil.EcologicalProtection`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第15条 | 生态保护及周边林地草原湿地保护修复 ∧ 荒山荒坡治理 ∧ 提升生态功能 ∧ 维持自然生态环境 四项全部成立 → 第15条要求成立。 | `art15_iff`, `art15_negated_iff`, `art15_edges` |

**未纳入本模块。** 保护修复、治理、生态功能及自然生态环境的具体认定，由外部事实或有权解释核定；“等生态功能”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第015条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-ecological-protection.json`](../../../data/semantic_coverage/black-soil-ecological-protection.json)。
