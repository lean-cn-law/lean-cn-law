## 《集会游行示威法》第二十八条：违反治安管理与未申请、未按许可进行的处罚

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第二十八条分两款规定违反治安管理行为的处罚，以及未申请、申请未获许可、未按许可内容进行且不听制止时公安机关可以处警告或者十五日以下拘留。

模块 `CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第28条第1款（违反治安管理处罚） | 举行集会、游行、示威 ∧ 有违反治安管理行为 ∧ 依照治安管理处罚法有关规定予以处罚 → 第1款要求成立。 | `art28_public_order_penalty_iff`, `art28_public_order_penalty_negated_iff`, `art28_public_order_penalty_edges` |
| 第28条第2款（未申请或未按许可处罚） | 举行活动 ∧ （未申请或申请未获许可 ∨ 未按许可目的、方式、标语、口号、起止时间、地点、路线进行且不听制止）∧ `detentionDays ≤ 15` ∧ 公安机关对负责人和直接责任人员处以警告或者拘留 → 第2款要求成立。 | `art28_permit_penalty_iff`, `art28_permit_penalty_negated_iff`, `art28_permit_penalty_edges` |

**未纳入本模块。** 违反治安管理行为、两种情形、负责人和直接责任人员及警告或拘留的具体认定，均由外部事实或有权解释核定；“十五日以下”以精确整数天数（`Nat`）表达并检查 15/16 日边界；“可以处以”为裁量性规范，由输入事实标明是否处罚。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题，引文含完整列举项）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-public-order-permit-penalties.json`](../../../data/semantic_coverage/assembly-public-order-permit-penalties.json)。
