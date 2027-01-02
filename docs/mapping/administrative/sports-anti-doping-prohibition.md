## 《体育法》第五十三条：体育运动中的反兴奋剂禁止

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第五十三条：国家提倡健康文明、公平竞争的体育运动，禁止在体育运动中使用兴奋剂。任何组织和个人不得组织、强迫、欺骗、教唆、引诱体育运动参加者在体育运动中使用兴奋剂，不得向体育运动参加者提供或者变相提供兴奋剂。

模块 `CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`，命名空间 `CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第53条第1款 | 提倡健康文明、公平竞争的体育运动 ∧ 未使用兴奋剂 → 第53条要求成立。 | `art53_anti_doping_prohibition_iff`, `art53_anti_doping_prohibition_negated_iff`, `art53_anti_doping_prohibition_edges` |
| 第53条第2款（supporting） | 未组织、强迫、欺骗、教唆、引诱使用兴奋剂 ∧ 未提供或变相提供兴奋剂；条号款号由定理固定。 | `art53_anti_doping_prohibition_iff`, `art53_supporting_provision` |

**未纳入本模块。** 兴奋剂及禁止行为的具体认定，均由外部规范或事实核定；禁止行为以“未发生”的事实入参。

**适用说明。** 第53条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingProhibition.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第053条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-anti-doping-prohibition.json`](../../../data/semantic_coverage/sports-anti-doping-prohibition.json)。
