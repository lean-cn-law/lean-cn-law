## 《集会游行示威法》第三十二条：破坏财物或侵害他人身体的赔偿责任

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第三十二条规定在举行集会、游行、示威过程中，破坏公私财物或者侵害他人身体造成伤亡的，除依法可以处罚外，还应当依法承担赔偿责任。

模块 `CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（民事赔偿责任） | 在举行集会、游行、示威过程中 ∧ 破坏公私财物或者侵害他人身体造成伤亡 ∧ 依法承担赔偿责任 → 第32条要求成立。 | `art32_civil_compensation_iff`, `art32_civil_compensation_negated_iff`, `art32_civil_compensation_edges` |

**未纳入本模块。** 破坏财物或侵害身体的认定及赔偿数额，均由外部事实或有权解释核定；依刑法或者治安管理处罚法的处罚另依相关法律处理。

**适用说明。** 第32条为三要件合取（民事赔偿独立于刑事或行政处罚）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CivilCompensationOnDamages.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-civil-compensation.json`](../../../data/semantic_coverage/assembly-civil-compensation.json)。
