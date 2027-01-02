## 《保险法》第二十四条：拒绝赔付通知及理由说明

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十四条：保险人依照本法第二十三条的规定作出核定后，对不属于保险责任的，应当自作出核定之日起三日内向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书，并说明理由。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条（拒绝赔付通知） | 依照第23条作出核定 ∧ 不属于保险责任 ∧ 自作出核定之日起三日内（`daysSinceAssessment ≤ 3`）∧ 发出拒绝赔偿或者拒绝给付保险金通知书 ∧ 说明理由 → 第24条要求成立。 | `art24_refusal_notice_iff`, `art24_refusal_notice_negated_iff`, `art24_refusal_notice_edges` |

**未纳入本模块。** 核定、责任归属、通知与理由的认定，均由外部事实或有权解释核定；三日期限以精确整数天数表达，边界算例涵盖第3日与第4日。

**适用说明。** 第24条为五要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/RefusalNotice.lean --check-downstream`（生成 21 个候选：21 有效、0 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第024条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-refusal-notice.json`](../../../data/semantic_coverage/insurance-refusal-notice.json)。
