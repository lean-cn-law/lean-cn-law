## 《海商法》第十三章前半海上保险合同：保险价值四套公式、保险金额上限、告知义务分层与保证条款时间切分

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract`。

第十三章前半（第二百四十至二百六十二条，23 条）落地 `MaritimeInsuranceContract.lean`（67 条定理），覆盖全部 23 条。本模块覆盖第一节一般规定（第 240 至 245 条）、第二节合同的订立、解除和转让（第 246 至 259 条）、第三节被保险人的义务（第 260 至 262 条）；第十三章第四节保险人的责任自第 263 条起，不在本模块范围内。

### 合同定义、内容与保险标的（第 240 至 242 条）

第 241、242 条的封闭列举以枚举承载：第 241 条八项合同内容由 `ContractContentItem` 枚举，`contractContentList` 恰为八项（`contract_content_list_has_eight`、`every_contract_content_listed`）；第 242 条七类可保标的由 `InsurableSubject` 枚举（船舶、货物、船舶营运收入、货物预期利润、船员工资和其他报酬、对第三人的责任、其他财产和责任费用），`insurable_subject_list_has_seven`、`every_insurable_subject_listed` 证明七类且穷尽。

第 240 条第二款的海上保险事故以 `isMaritimeInsuranceAccident` 承载「约定 + 海上事故或者与海上航行有关的内河、陆上事故」的结构，`maritime_insurance_accident_scope` 给出内河陆上事故属之、未经约定的事故不属之的判定。第 242 条第二款再保险时原被保险人原则上不享有再保险利益，`original_insured_no_reinsurance_benefit_by_default` 证明无另行约定时该利益为假。

### 保险价值：约定优先与四套法定公式（第 243 条）

`compensationValueBasis (agreedValue : Option Nat) (statutoryValue : Nat)` 记录第一款「有书面约定取约定价值、未约定按法定公式」：`compensation_value_basis_agreed_or_statutory` 证明有约定时取约定值、无约定时取法定值。未约定时四套法定公式分别由

- `shipInsurableValue`：船壳、机器、设备的价值，以及船上燃料、物料、索具、给养、淡水的价值和保险费的总和（九项之和）；
- `cargoInsurableValue`：起运地发票价格或者非贸易商品在起运地的实际价值，以及运费和保险费的总和；
- `freightInsurableValue`：承运人应收运费总额和保险费的总和；
- `otherInsurableValue`：保险标的实际价值和保险费的总和；

承载。`ship_and_cargo_values_formula`、`freight_and_other_values_formula` 逐项展开四套公式，四个公式**均含保险费** `insurancePremium`。

### 保险金额上限与超过部分无效（第 244 条）

第二百四十四条规定保险金额不得超过保险价值，超过部分无效。`effectiveInsuredAmount = min 保险金额 保险价值`：`effective_amount_equals_insured_when_within` 证明不超过时就是保险金额，`effective_amount_equals_value_when_excess` 证明超过时截断为保险价值。`voidExcess = 保险金额 − 有效保险金额`：`excess_part_void` 证明超过时超过部分等于保险金额减保险价值且为正，`excess_zero_when_within` 证明未超过时无无效部分。

### 告知义务与分层后果（第 247、248 条）

`disclosureDuty` 取「合同订立前、被保险人知道或者应当知道、情况重要、且保险人并非已知而未询问」四要件；`disclosure_duty_scope` 给出等价式，`insurer_known_unasked_or_after_conclusion_no_duty` 证明保险人已知且未询问的无需告知、合同订立后不属本条义务。

`DisclosureFault` 分故意与非故意两档：

- **故意不告知**：`insurerMayDemandAdditionalPremium .intentional = false`、`premiumRefundableOnRescission .intentional … = false`、`insurerLiableBeforeRescission .intentional … = false`，三者在 `intentional_nondisclosure_consequences` 中合取——不得要求增加保险费、不退还保险费、解除前损失不承担赔偿责任。
- **非故意不告知**：保险人可解除合同或者要求相应增加保险费（`negligent_nondisclosure_additional_premium`）；退费规则由 `premium_refund_rules_after_rescission` 固定——保险责任开始前解除退全部保费，开始后解除退未到期保费，但航次保险合同可以不退；`negligent_nondisclosure_liability` 证明解除前损失原则赔偿、未告知情况对事故发生有影响的除外。
- 解除权自知道或者应当知道解除事由之日起超过三十日不行使而消灭：`rescission_right_extinguished_after_thirty_days` 证明第三十日仍存、第三十一日消灭。

### 格式条款的提示说明义务（第 249 条）

第一款两项义务共用 `clausePromptDutyTriggered` 的范围：免除或者减轻保险人责任的条款本身即属重大利害条款，其他与被保险人有重大利害关系的条款也在范围内。按 `(免责或减责, 重大利害)` 记，`(true,false)`、`(true,true)`、`(false,true)` 均须提示，`(false,false)` 不触发（`standard_clause_prompt_duty_trigger`、`standard_clause_prompt_duty_iff`）。依请求说明另算：`clauseExplanationDutyTriggered` 还要求被保险人提出请求。已提示不免除说明义务，普通条款即使有人请求也不触发本款特别说明义务（`standard_clause_explanation_duty_cases`、`standard_clause_explanation_duty_iff`）。

第二款只判断被保险人的主张资格。`clauseDisclosureBreached` 汇合未依法提示（`clausePromptDutyBreached`）和未依请求明确说明（`clauseExplanationDutyBreached`）两种违反。`insuredMayAssertClauseNotPart` 要求范围内条款存在至少一种违反，且该违反致被保险人未注意或未理解（`failedToNoticeOrUnderstand`），并排除知道或应当知道条款内容的情形（`insured_may_assert_clause_not_part_iff`）。

已提示的范围内条款，只有被保险人提出请求、保险人未明确说明、存在上述因果结果且知情例外不成立，才可主张（`prompted_clause_claim_iff`）。`requested_explanation_not_given_supports_claim` 覆盖 `(true,false)` 和 `(true,true)`。未提示的非免责重大条款仍可满足主张要件（`non_exemption_major_clause_breach_supports_claim`）。普通条款、已履行义务或知情例外成立时均不可主张（`ordinary_clause_without_major_interest_no_claim`、`compliant_disclosure_no_claim`、`knowing_insured_cannot_assert_clause_not_part`、`knowing_insured_exception`）。

### 订约时已知标的损失或者不可能损失（第 250 条）

`insurerLiableWhenSubjectAlreadyLost` 以「被保险人知道或者应当知道且标的已损失」的否命题为保险人赔偿责任；`insurerMayKeepPremiumOnKnownLoss` 记录保险人仍有权收取保险费；`insurerKnewSubjectImpossibleToLose` 记录保险人已知或者应知标的已不可能损失，此时被保险人有权收回已付保险费。`known_loss_at_conclusion_and_impossible_loss` 将三者合取。

### 重复保险（第 251 条）

重复保险的构成与比例分摊沿用与《保险法》第五十六条相同的 `Cover`、`isDoubleInsurance`、`statutoryShares`、`statutoryDenominator`、`shares_conserve_payable` 等判据；这些判据层内联于本海商法模块（现行 main 的保险法模块已改用 `Portfolio`/`Qualifies` 新接口），不依赖其它法律模块。海商法第 251 条特有口径由 `highestInsurableValue` 承载：

- 第 251 条第三款「保险价值以各保险合同中最高的保险价值为准」：`highest_insurable_value_dominates` 证明任一合同保险价值不超过最高者；`maritimeDoubleCompensationValue` 与 `maritime_double_uses_highest_contract_value`（合同价值 300、500、400 中取 500）固定该口径。
- `maritimeDoubleInsurance covers values = isDoubleInsurance covers (highestInsurableValue values)`：`maritime_double_requires_sum_exceeds_highest_value` 证明以最高保险价值为准时保险金额总和仍须超过该价值。
- 第 251 条第一款赔偿总额以受损价值为限：`maritime_double_aggregate_capped`；第二款按保险金额比例分摊：`maritime_double_shares_conserve`（分摊分子之和 = 应付额 × 保险金额总和）；超付保险人的追偿：`excessPaidOverShare`、`excess_paid_insurer_recovers_from_others`。

### 解除、转让与预约保险（第 252 至 259 条）

- 第 252 条：保险责任开始前被保险人可以解除合同，退还保险费并支付手续费（`insured_may_rescind_before_coverage`）。
- 第 253 条：责任开始后无法定或者约定情形的不得解除（`after_coverage_rescission_rules`）；第二款保费切分以 `premiumForPeriod` 承载，`rescission_premium_conserves` 证明「开始日至解除日保费 + 解除日至届满日保费 = 全程保费」的守恒。
- 第 254 条：海上货物运输和船舶航次保险责任开始后被保险人不得要求解除（`cargo_voyage_insurance_no_rescission_after_start`）。
- 第 255 条：货运保险单转让的效力与未付保费时被保险人与受让人的连带责任（`cargo_insurance_transfer_effects`）。
- 第 256 条：船舶保险合同转让须保险人同意；未经同意的，自转让时解除，航次中至航次终了时解除（`ship_insurance_transfer_consent_and_timing`）；解除后未到期保费退还（`ship_transfer_rescission_premium_refund`）。
- 第 257 条：预约保险合同采用书面形式（`open_cover_written_form_required`）。
- 第 258 条：应被保险人要求分别签发保险单证，与预约保险合同不一致时以分别签发的保险单证为准（`separate_policy_controls_on_inconsistency`）。
- 第 259 条：故意未申报或者错误申报的该次运输不承担赔偿责任但仍有权收取保险费（`open_cover_intentional_nondisclosure`）；非故意未申报或者错误申报的可以补报或者更正，保险人有权依据第 243 条第二款保险价值计算赔偿（`open_cover_negligent_correction_and_default_rule`）；本条在没有约定或者没有不同约定时适用。

### 保险费支付与保证条款（第 260、261 条）

第 260 条：`immediatePremiumPayment` 记录合同订立后立即支付保险费的原则，`mayRefusePolicyBeforePremium` 记录支付前保险人可以拒绝签发保险单证（`premium_payment_and_policy_issuance_rules`）。

第 261 条以 `WarrantyStage` 三分时间轴、`insurerLiableForWarrantyBreach` 承载责任：

1. **违反保证条款前**发生的损失，保险人应当承担赔偿责任；
2. **违反保证条款之时至解除合同通知到达前**发生的损失，保险人不承担保险责任，但被保险人证明「违反保证对事故发生没有影响」或者「事故发生在已纠正违反行为之后」的除外；
3. **解除合同通知到达后**，合同已解除，不再承担保险责任。

`warranty_breach_time_split` 将五个判定情形合取证明。解除须书面通知、自通知到达被保险人时解除（`warranty_rescission_requires_written_notice_delivery`）；违反保证时保险人可选择解除合同或者要求修改承保条件、增加保险费（`warranty_breach_remedies`）。

### 通知与防止或者减少损失（第 262 条）

`immediateNoticeAndMitigationDuty`、`followInsurerSpecialNotice` 记录立即通知、采取合理措施与遵照特别通知的义务（`accident_notice_and_mitigation_duties`）；`insurerLiableForExpandedLoss` 与 `expanded_loss_not_covered` 证明违反前款造成的扩大损失保险人不承担赔偿责任。

### 建模边界与解释空白

1. 金额、保险价值、保险费、受损价值以「分」为单位的 Nat 整数记录，不设舍入；`premiumForPeriod` 以日费率乘期间天数承载第 253 条第二款的保费切分。
2. 保险金额、保险费以约定为原则；第 243 条第一款的「书面约定」只以 `Option Nat` 区分有无约定，不展开书面形式效力。
3. **待补解释空白（建模口径）**：第 261 条只明文规定「违反保证之前」与「违反保证之时至解除通知到达前」两个阶段的责任，未单独明示解除通知到达后的责任；本模块依合同解除的后果将 `afterRescissionNotice` 记为不承担保险责任，属条文未明示的衔接口径，登记为解释空白。
4. 第 248 条非故意不告知且责任开始后解除航次保险合同的，条文用「可以不退还保险费」；本模块以 `premiumRefundableOnRescission … = false` 记录保险人可不退，属授权性裁量，不是强制不退。
5. 被保险人或者保险人是否「知道或者应当知道」、重要情况是否影响事故发生、保险责任是否开始、是否属于航次保险、合同是否另有约定、船舶转让是否取得同意、违反保证后是否纠正等属外部事实，只以 Bool 输入或者外部参数记录，不展开证明。
6. 第 259 条第三款直接转致第 243 条第二款保险价值，本模块只以 `openCoverUsesStatutoryValueOnNegligentMisdeclaration` 记录该转致关系，具体数值由第 243 条的四套公式承载。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 合同定义、内容与保险标的（第 240 至 242 条） | `contract_content_list_has_eight`、`every_contract_content_listed`、`insurable_subject_list_has_seven`、`every_insurable_subject_listed`、`maritime_insurance_accident_scope`、`original_insured_no_reinsurance_benefit_by_default` |
| 保险价值：约定优先与四套法定公式（第 243 条） | `compensation_value_basis_agreed_or_statutory`、`ship_and_cargo_values_formula`、`freight_and_other_values_formula` |
| 保险金额上限与超过部分无效（第 244 条） | `effective_amount_equals_insured_when_within`、`effective_amount_equals_value_when_excess`、`excess_part_void`、`excess_zero_when_within` |
| 告知义务与分层后果（第 247、248 条） | `disclosure_duty_scope`、`insurer_known_unasked_or_after_conclusion_no_duty`、`intentional_nondisclosure_consequences`、`negligent_nondisclosure_additional_premium`、`premium_refund_rules_after_rescission`、`negligent_nondisclosure_liability`、`rescission_right_extinguished_after_thirty_days` |
| 格式条款的提示说明义务（第 249 条） | `standard_clause_prompt_duty_trigger`、`standard_clause_prompt_duty_iff`、`standard_clause_explanation_duty_cases`、`standard_clause_explanation_duty_iff`、`non_exemption_major_clause_breach_supports_claim`、`ordinary_clause_without_major_interest_no_claim`、`requested_explanation_not_given_supports_claim`、`prompted_clause_claim_iff`、`knowing_insured_cannot_assert_clause_not_part`、`knowing_insured_exception`、`compliant_disclosure_no_claim`、`insured_may_assert_clause_not_part_iff` |
| 订约时已知标的损失或者不可能损失（第 250 条） | `known_loss_at_conclusion_and_impossible_loss` |
| 重复保险（第 251 条） | `shares_conserve_payable`、`highest_insurable_value_dominates`、`maritime_double_uses_highest_contract_value`、`maritime_double_requires_sum_exceeds_highest_value`、`maritime_double_aggregate_capped`、`maritime_double_shares_conserve`、`excess_paid_insurer_recovers_from_others` |
| 解除、转让与预约保险（第 252 至 259 条） | `insured_may_rescind_before_coverage`、`after_coverage_rescission_rules`、`rescission_premium_conserves`、`cargo_voyage_insurance_no_rescission_after_start`、`cargo_insurance_transfer_effects`、`ship_insurance_transfer_consent_and_timing`、`ship_transfer_rescission_premium_refund`、`open_cover_written_form_required`、`separate_policy_controls_on_inconsistency`、`open_cover_intentional_nondisclosure`、`open_cover_negligent_correction_and_default_rule` |
| 保险费支付与保证条款（第 260、261 条） | `premium_payment_and_policy_issuance_rules`、`warranty_breach_time_split`、`warranty_rescission_requires_written_notice_delivery`、`warranty_breach_remedies` |
| 通知与防止或者减少损失（第 262 条） | `accident_notice_and_mitigation_duties`、`expanded_loss_not_covered` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeInsuranceContract.lean` | `maritime_law` | 2025-10-28 | 第 240 至 262 条 | 67 |

主法源取第二百四十三条（保险价值的约定与四套法定公式），其余二十二条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 61 项实质判断，模型值即该元组，故法源与判断闭合于同一依赖闭包。另有 7 个 `@[legal_model]` 定义（`totalSumInsured`、`sameSubjectMatter`、`sameInsurableInterest`、`sameInsuredEvent`、`multipleInsurers`、`exceedsInsuredValue`、`isDoubleInsurance`）是第 251 条重复保险的内联判据层，作为 `maritimeDoubleInsurance` 等判断的构成部分，不单列于 `moduleJudgments`。`statuteText` 等 23 段引文逐字取自 `corpus/maritime_law.md`。
