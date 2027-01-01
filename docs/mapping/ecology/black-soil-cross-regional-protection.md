## 《黑土地保护法》第二十四条：粮食主销区参与与跨区域投入保护机制

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第二十四条：国家鼓励粮食主销区通过资金支持、与四省区建立稳定粮食购销关系等经济合作方式参与黑土地保护，建立健全黑土地跨区域投入保护机制。

模块 `CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`，命名空间 `CnLaw.Semantics.BlackSoil.CrossRegionalProtection`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条 | 鼓励粮食主销区参与黑土地保护 ∧ 建立健全跨区域投入保护机制 两项均成立 → 第24条要求成立。 | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**未纳入本模块。** 粮食主销区、四省区、经济合作方式及跨区域投入保护机制的具体认定，由外部事实或有权解释核定；“等经济合作方式”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-cross-regional-protection.json`](../../../data/semantic_coverage/black-soil-cross-regional-protection.json)。
