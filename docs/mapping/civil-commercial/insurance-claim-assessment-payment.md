## 《保险法》第二十三条：核定、通知、赔付期限与禁止非法干预

《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）第二十三条分三款规定保险人对索赔请求的核定、通知与赔付期限，未及时履行的赔偿责任，以及禁止非法干预与限制取得保险金权利。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`，命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`。与既有 `Insurance` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条第1款（及时核定） | 收到请求 ∧ 及时作出核定 → 第1款前段要求成立。 | `art23_prompt_assessment_iff`, `art23_prompt_assessment_negated_iff`, `art23_prompt_assessment_edges` |
| 第23条第1款（复杂情形三十日） | 情形复杂 ∧ 非合同另有约定 ∧ `assessmentDays ≤ 30` → 第1款复杂情形期限要求成立。 | `art23_complex_case_deadline_iff`, `art23_complex_case_deadline_negated_iff`, `art23_complex_case_deadline_edges` |
| 第23条第1款（通知核定结果） | 将核定结果通知被保险人或者受益人 → 第1款通知要求成立。 | `art23_assessment_notice_iff`, `art23_assessment_notice_negated_iff`, `art23_assessment_notice_edges` |
| 第23条第1款（协议后十日赔付） | 属于保险责任 ∧ 达成协议 ∧ `paymentDays ≤ 10` → 第1款十日期限要求成立。 | `art23_payment_within_ten_days_iff`, `art23_payment_within_ten_days_negated_iff`, `art23_payment_within_ten_days_edges` |
| 第23条第1款（约定期限履行） | 合同对赔付期限有约定 ∧ 按约定履行 → 第1款约定履行要求成立。 | `art23_contract_period_payment_iff`, `art23_contract_period_payment_negated_iff`, `art23_contract_period_payment_edges` |
| 第23条第2款（未及时履行责任） | 未及时履行前款义务 ∧ 因此造成损失 → 除支付保险金外赔偿损失。 | `art23_failure_to_perform_liability_iff`, `art23_failure_to_perform_liability_negated_iff`, `art23_failure_to_perform_liability_edges` |
| 第23条第3款（禁止非法干预） | 不存在非法干预 ∧ 不存在限制取得保险金权利 → 第3款要求成立。 | `art23_no_illegal_interference_iff`, `art23_no_illegal_interference_negated_iff`, `art23_no_illegal_interference_edges` |

**未纳入本模块。** 收到请求、核定、通知、属于保险责任、达成协议、合同约定、损失与非法干预等具体认定，均由外部事实或有权解释核定；“三十日内”“十日内”以精确整数天数（`Nat`）表达并检查 30/31 与 10/11 日边界。

**适用说明。** 分款及分句建模，第1款多个模型共用第1款完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimAssessmentAndPayment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimAssessmentAndPayment.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-claim-assessment-payment.json`](../../../data/semantic_coverage/insurance-claim-assessment-payment.json)。
