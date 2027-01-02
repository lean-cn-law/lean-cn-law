## 《海商法》第十三章后半海上保险赔偿与给付：全损三分、委付代位与赔偿上限

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity`。

第十三章后半（第二百六十三至二百八十二条，20 条）落地 `MaritimeInsuranceIndemnity.lean`（49 条定理），覆盖第四节保险人的责任（第 263 至 270 条）、第五节保险标的的损失和委付（第 271 至 276 条）、第六节保险赔偿的支付（第 277 至 282 条）。赔偿上限与比例结构衔接前一模块 `MaritimeInsuranceContract.lean` 的 `effectiveInsuredAmount = min 保险金额 保险价值`（第 244 条）。

### 及时支付、赔偿上限与不足额比例（第 263、264 条）

第 263 条的及时支付义务以 `insurerPromptPaymentDuty` 记录。第 264 条的赔偿上限由 `lossIndemnity` 承载：全损赔 `totalLossPayable`（即 `effectiveInsuredAmount`），部分损失赔 `partialLossPayable`——保险金额不超过保险价值时按 `损失 × 保险金额 ÷ 保险价值` 比例赔付，再以保险金额封顶；保险金额超过保险价值时以有效保险金额截断。`loss_indemnity_le_sum_insured` 证明全损与部分损失两种情形下赔偿均不超过保险金额，`proportional_partial_payable_le_loss` 证明不足额比例赔付不超过损失本身，`full_insurance_partial_loss_recovery` 证明足额保险且损失不超过保额时按实际损失赔偿。

### 多次事故的累积（第 265 条）

`perAccidentPayable` 以有效保险金额为每次事故的限额，`aggregateAccidentPayable` 是各次事故赔付的累加、不设保单期间总额上限，`aggregate_can_exceed_sum_insured` 以两次各 80、保额 100、合计 160 的情形证成「总和超过保险金额仍应赔偿」。同条但书的例外由 `successiveAccidentPayable` 承载：`priorPartialUnrepaired` 与 `newIsTotalLoss` 同时成立时只赔有效保险金额（即按全部损失赔偿），不叠加先前部分损失，`unrepaired_partial_then_total_loss_pays_total` 给出全称定理。

### 施救费用、共同海损分摊与除外责任（第 266 至 270 条）

- 第 266 条：`sueAndLabourPayable` 在损失赔偿之外另行支付施救、检验、估价与执行特别通知的费用；费用支付本身以有效保险金额为限（`sue_and_labour_le_cap`），不足额时按保险金额与保险价值比例支付；`sue_and_labour_paid_in_addition` 证明足额保险、费用不超过保额时合计为「损失赔偿 + 费用」，`sue_and_labour_expense_can_exceed_indemnity` 以全损 100 加费用 50 合计 150 证明费用不挤占损失赔偿额度。
- 第 267 条：`generalAveragePayable` 在保险金额低于共同海损分摊价值时按保险金额与分摊价值的比例赔偿，否则全额赔偿分摊额（`general_average_full_insurance_pays_full`、`general_average_under_insurance_proportional`）。
- 第 268 条：`insurerLiableForIntentionalLoss` 记录故意造成的损失不赔（`intentional_loss_not_paid`）。
- 第 269 条：`cargoExcludedByStatute` 覆盖六类法定原因（航行迟延、交货迟延、行市变化、自然损耗、本身缺陷与自然特性、包装不当），`insurerLiableForCargoLoss` 记录「合同另有约定」优先；`cargo_statutory_exclusions`、`cargo_agreement_overrides_exclusions` 分别证成免责与约定优先。
- 第 270 条：`shipExcludedByStatute` 覆盖不适航与自然磨损、锈蚀，`unseaworthiness_exclusion_and_time_policy_exception` 证明定期保险中被保险人不知道且不应当知道的不适航不属免责；`insurerLiableForFreightLoss` 证明运费保险适用前款（`freight_insurance_applies_ship_exclusion_rule`）。

### 损失三分与实际全损（第 271、273、274 条）

实际全损的三种情形由 `isActualTotalLoss` 承载：灭失、受到严重损坏完全失去原有形体或者效用、不能再归被保险人拥有（`actual_total_loss_three_causes`）。`isPartialLoss` 为「不属于实际全损和推定全损」（`partial_loss_iff_not_total`），`classifyLoss` 给出实际全损优先的三分分类，`loss_kind_exhaustive` 证明三类穷尽。`missingVesselDeemedActualTotalLoss` 承载第 274 条：满六十日仍无消息且合同没有相反约定的视为实际全损（`missing_sixty_days_deemed_actual_total_loss`），未满六十日不视为（`missing_before_sixty_not_deemed`），合同另有约定排除适用（`missing_contract_override`）。

### 推定全损的临界判据（第 272 条）

`shipConstructiveTotalLoss inevitable avoidCost insurableValue` 为「实际全损不可避免，或者避免实际全损所需费用超过保险价值」；`cargoConstructiveTotalLoss` 的货物版本以「所需费用 + 继续将货物运抵目的地的费用」之和为比较对象。`ship_constructive_total_loss_boundary_strict` 与 `cargo_constructive_total_loss_boundary_strict` 证明费用恰好等于保险价值且并非不可避免时为假、超过 1 分为真——条文用「超过」，临界点在不构成推定全损一侧。`constructive_total_loss_when_inevitable` 证明实际全损不可避免时不论费用多少均成立。

### 委付（第 275、276 条）

`abandonmentDutyTriggered` 记录推定全损且要求按全部损失赔偿时应委付保险标的；`abandonmentClaimValid` 要求合理时间与不得附条件；`abandonmentResponse` 以 `accepted / declined / deemedDeclined` 承载保险人接受、不接受以及未在合理时间内通知而「视为不接受」；`abandonmentWithdrawable` 证明接受后的委付不得撤回。`abandonmentEffect` 证明接受委付后被保险人对委付财产的全部权利和义务转移给保险人（`accepted_abandonment_transfers_all_rights_and_duties`）。

### 代位、扣减与退出（第 277 至 280 条）

`insurerMayRequireClaimProof` 记录支付赔偿前要求证明资料的权利；`subrogationTriggered` 以「第三人造成」与「保险人已支付赔偿」为触发，`subrogatedClaimAmount = min 对第三人请求权 已付赔偿`，`subrogated_claim_limited_to_indemnity_paid` 证明代位范围以赔付金额为限。`abandonmentTransferObject` 与 `subrogationTransferObject` 分别把转移对象记为 `subjectMatterRightsAndDuties`（委付财产上的权利义务）与 `thirdPartyClaimRight`（对第三人的赔偿请求权），`abandonment_and_subrogation_transfer_different_objects` 证明二者不同。第 279 条以 `insurerMayReduceForWaiverOrFault` 与 `reducedIndemnity` 承载相应扣减，`reduced_indemnity_le` 证明扣减后不超过原赔偿额；第 280 条以 `payableAfterThirdPartyRecovery` 与 `refundFromInsurer` 承载抵扣与超额退还，`third_party_offset_prevents_double_recovery` 证明避免双重受偿，`excess_recovery_refunded` 证明超额部分应退还。

### 保险人放弃权利与全损后的权利取得（第 281、282 条）

第 281 条以 `insurerMayAbandonSubjectRightsToDischarge`（放弃权利 + 全额支付约定赔偿）、`abandonmentNoticeWithinSevenDays`（七日内通知，`seven_day_notice_boundary` 证明第七日与第八日的边界）与 `preNoticeMitigationCostsRepayable`（通知前的合理费用偿还）承载。第 282 条以 `insurerAcquiresAllSubjectRights`、`insurerAcquiresPartialSubjectRights` 与 `insurerSubjectRightShare` 承载：全损且支付全部保险金额、非第 281 条情形时，足额保险取得全部权利（`full_insurance_total_loss_acquires_all_rights`），不足额保险按保险金额与保险价值比例取得部分权利（`under_insurance_acquires_partial_rights`），比例份额小于 100%（`under_insurance_right_share_less_than_full`）。

### 建模边界与解释空白

1. 金额、保险价值、费用与赔偿额以「分」为单位的 Nat 整数记录，比例赔付用 Nat 除法，不引入舍入；修复费用、检验费用、扣减额等数值作为输入参数。
2. **解释空白（第 272 条判断主体与时点）**：「认为实际全损已经不可避免」由谁、在何时认定，条文未明确；本模块以外部 Bool 输入 `inevitable` 承载，不展开认定程序。
3. **解释空白（第 275 条合理时间）**：「合理的时间」未定具体期限；本模块以 Bool 输入 `notifiedInTime` 与 `reasonableTime` 承载，交由外部事实认定。
4. **解释空白（第 266 条双重限额的叠加顺序）**：不足额保险时「按比例支付」与「以相当于保险金额的数额为限」的先后关系，条文未明确；本模块先按比例计算再以有效保险金额封顶，登记为建模口径。
5. **解释空白（实际全损与推定全损竞合）**：第 273 条把部分损失定义为不属于实际全损和推定全损，未明确实际全损已发生时是否仍认定推定全损；`classifyLoss` 以实际全损优先，登记为解释空白。
6. **解释空白（第 279、280 条「相应扣减」数额）**：条文只规定可以相应扣减/抵扣，未给出扣减数额的确定规则；本模块以扣减额、已从第三人取得赔偿额作为输入参数。
7. **建模口径（第 265 条）**：每次事故赔付以有效保险金额为限，不重复展开第 264 条的不足额比例；「部分损失后未经修复又发生全部损失」中的「全部损失」以外部 Bool 输入承载其判别结果。
8. 是否故意、是否适航、是否知道或者应当知道、是否合同另有约定、费用是否必要且合理等属外部认定的事实，只以 Bool 输入承载，不展开证明。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 及时支付、赔偿上限与不足额比例（第 263、264 条） | `loss_indemnity_le_sum_insured`、`proportional_partial_payable_le_loss`、`full_insurance_partial_loss_recovery` |
| 多次事故的累积（第 265 条） | `aggregate_can_exceed_sum_insured`、`unrepaired_partial_then_total_loss_pays_total` |
| 施救费用、共同海损分摊与除外责任（第 266 至 270 条） | `sue_and_labour_le_cap`、`sue_and_labour_paid_in_addition`、`sue_and_labour_expense_can_exceed_indemnity`、`general_average_full_insurance_pays_full`、`general_average_under_insurance_proportional`、`intentional_loss_not_paid`、`cargo_statutory_exclusions`、`cargo_agreement_overrides_exclusions`、`unseaworthiness_exclusion_and_time_policy_exception`、`freight_insurance_applies_ship_exclusion_rule` |
| 损失三分与实际全损（第 271、273、274 条） | `actual_total_loss_three_causes`、`partial_loss_iff_not_total`、`loss_kind_exhaustive`、`missing_sixty_days_deemed_actual_total_loss`、`missing_before_sixty_not_deemed`、`missing_contract_override` |
| 推定全损的临界判据（第 272 条） | `ship_constructive_total_loss_boundary_strict`、`cargo_constructive_total_loss_boundary_strict`、`constructive_total_loss_when_inevitable` |
| 委付（第 275、276 条） | `accepted_abandonment_transfers_all_rights_and_duties` |
| 代位、扣减与退出（第 277 至 280 条） | `subrogated_claim_limited_to_indemnity_paid`、`abandonment_and_subrogation_transfer_different_objects`、`reduced_indemnity_le`、`third_party_offset_prevents_double_recovery`、`excess_recovery_refunded` |
| 保险人放弃权利与全损后的权利取得（第 281、282 条） | `seven_day_notice_boundary`、`full_insurance_total_loss_acquires_all_rights`、`under_insurance_acquires_partial_rights`、`under_insurance_right_share_less_than_full` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeInsuranceIndemnity.lean` | `maritime_law` | 2025-10-28 | 第 263 至 282 条 | 49 |

主法源取第二百七十二条（推定全损的临界判据），其余十九条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 46 项实质判断（全部 46 个 `@[legal_model]` 定义均在元组中），模型值即该元组，故法源与判断闭合于同一依赖闭包。`statuteText` 等 20 段引文逐字取自 `corpus/maritime_law.md`。
