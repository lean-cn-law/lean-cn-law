## 《集会游行示威法》第一条：立法目的与宪法依据

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第一条：为了保障公民依法行使集会、游行、示威的权利，维护社会安定和公共秩序，根据宪法，制定本法。

模块 `CnLaw.Semantics.Constitutional.Assembly.Purpose`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.Purpose`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（立法目的） | 保障公民依法行使集会、游行、示威权利 ∧ 维护社会安定和公共秩序 ∧ 根据宪法 → 第1条要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 权利保障、社会安定与公共秩序及宪法依据的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Purpose.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-purpose.json`](../../../data/semantic_coverage/assembly-purpose.json)。
