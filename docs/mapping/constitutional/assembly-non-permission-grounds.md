## 《集会游行示威法》第十二条：不予许可的情形

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第十二条列举申请举行集会、游行、示威不予许可的四项情形。

模块 `CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条（不予许可情形） | 申请举行集会、游行、示威 ∧ 属于第(一)至(四)项情形之一 → 不予许可，第12条要求成立。 | `art12_non_permission_grounds_iff`, `art12_non_permission_grounds_negated_iff`, `art12_non_permission_grounds_edges` |

**未纳入本模块。** 申请行为及四项情形是否成立的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第12条为申请行为与四项情形析取的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题，引文含完整列举项）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/NonPermissionGrounds.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-non-permission-grounds.json`](../../../data/semantic_coverage/assembly-non-permission-grounds.json)。
