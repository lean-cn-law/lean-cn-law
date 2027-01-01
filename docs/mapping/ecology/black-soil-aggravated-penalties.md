## 《黑土地保护法》第三十五条：造成污染、水土流失的从重处罚

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第三十五条：造成黑土地污染、水土流失的，分别依照污染防治、水土保持等有关法律法规的规定从重处罚。

模块 `CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`，命名空间 `CnLaw.Semantics.BlackSoil.AggravatedPenalties`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条 | 造成污染时按污染防治等法规从重处罚 ∧ 造成水土流失时按水土保持等法规从重处罚 两项条件规范均成立 → 第35条要求成立。 | `art35_iff`, `art35_negated_iff`, `art35_edges` |

**未纳入本模块。** 黑土地污染、水土流失及适用法律法规的具体认定，由外部事实或有权解释核定；“等法律法规”为不穷尽列举。

**适用说明。** 两项条件规范 `condition.not.or consequence` 强克莱尼合取；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.AggravatedPenalties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AggravatedPenalties.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-aggravated-penalties.json`](../../../data/semantic_coverage/black-soil-aggravated-penalties.json)。
