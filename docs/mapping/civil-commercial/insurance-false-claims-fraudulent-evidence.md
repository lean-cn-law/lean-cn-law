## 《保险法》第二十七条：虚假报案、故意制造事故与伪造证据

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十七条分四款规定虚假报案、故意制造保险事故、使用伪造变造证据及前三款行为的返还或赔偿责任。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第27条第1款（虚假报案） | 未发生保险事故 ∧ 谎称发生 ∧ 提出赔付请求 → 保险人有权解除合同并不退还保险费。 | `art27_false_accident_claim_iff`, `art27_false_accident_claim_negated_iff`, `art27_false_accident_claim_edges` |
| 第27条第2款主句（故意制造事故） | 投保人、被保险人故意制造保险事故 → 保险人有权解除合同且不承担赔付责任。 | `art27_intentional_accident_iff`, `art27_intentional_accident_negated_iff`, `art27_intentional_accident_edges` |
| 第27条第2款但书（不退保费及其例外） | 故意制造事故 ∧ 非本法第43条规定情形 → 不退还保险费。 | `art27_intentional_accident_no_refund_iff`, `art27_intentional_accident_no_refund_negated_iff`, `art27_intentional_accident_no_refund_edges` |
| 第27条第3款（伪造变造证据） | 保险事故发生后 ∧ 使用伪造变造证据 ∧ 编造虚假原因或夸大损失 → 保险人对虚报部分不承担赔付责任。 | `art27_fraudulent_evidence_iff`, `art27_fraudulent_evidence_negated_iff`, `art27_fraudulent_evidence_edges` |
| 第27条第4款（返还或赔偿） | 有前三款行为之一 ∧ 致使保险人支付保险金或者支出费用 → 应当退回或者赔偿。 | `art27_return_or_compensate_iff`, `art27_return_or_compensate_negated_iff`, `art27_return_or_compensate_edges` |

**未纳入本模块。** 是否未发生事故、谎称、故意制造、伪造变造、编造夸大、第43条规定情形及费用支出等具体认定，均由外部事实或有权解释核定；第43条具体内容不在本模型。

**适用说明。** 分款及分句建模，第2款两个模型共用第2款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.FalseClaimsAndFraud`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/FalseClaimsAndFraud.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第027条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-false-claims-fraudulent-evidence.json`](../../../data/semantic_coverage/insurance-false-claims-fraudulent-evidence.json)。
