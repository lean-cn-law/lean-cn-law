## 《集会游行示威法》第三十六条：施行日期

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第三十六条：本法自公布之日起施行。

模块 `CnLaw.Semantics.Constitutional.Assembly.Commencement`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.Commencement`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条（施行日期） | 本法自公布之日起施行 → 第36条要求成立。 | `art36_commencement_iff`, `art36_commencement_negated_iff`, `art36_commencement_edges` |

**未纳入本模块。** 公布日期与施行日期的认定，均由外部事实或有权解释核定。

**适用说明。** 第36条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Commencement.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-commencement.json`](../../../data/semantic_coverage/assembly-commencement.json)。
