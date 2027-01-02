## 《集会游行示威法》第十九条：禁止扰乱、冲击和破坏依法举行的活动

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第十九条：依法举行的集会、游行、示威，任何人不得以暴力、胁迫或者其他非法手段进行扰乱、冲击和破坏。

模块 `CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条（禁止扰乱破坏） | 依法举行集会、游行、示威 ∧ 不存在（以暴力、胁迫或者其他非法手段 ∧ 进行扰乱、冲击和破坏）→ 第19条要求成立。 | `art19_protection_from_disruption_iff`, `art19_protection_from_disruption_negated_iff`, `art19_protection_from_disruption_edges` |

**未纳入本模块。** 依法举行、暴力胁迫或其他非法手段及扰乱冲击破坏的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第19条为依法举行前提与禁止性规则的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.ProtectionFromDisruption`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ProtectionFromDisruption.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-protection-disruption.json`](../../../data/semantic_coverage/assembly-protection-disruption.json)。
