## 《海商法》第九章海难救助：无效果无报酬、报酬上限与特别补偿

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage`。

第九章（第一百八十至二百零一条，22 条）落地 `MaritimeSalvage.lean`（146 条定理），覆盖全部 22 条。

### 适用范围、用语与排除（第一百八十至一百八十三条）

第一百八十条第一款的适用范围由 `salvageScopeOk` 刻画（在海上或者与海相通的可航水域 + 对遇险船舶或者其他财产的救助），缺任一要件即不适用（`salvage_scope_outside_waters`、`salvage_scope_not_vessel_or_property`）；第二款把非用于军事或者政府公务的船艇纳入（`nonMilitaryCraftSalvageCovered`），军事、政府公务船艇被排除（`military_or_government_craft_excluded`）。第三款的补充性与强制性由 `mandatoryArticle` 与 `chapterRuleEffective` 分开：第一百八十五、一百八十六、一百八十七条为强制条款（`article_185_mandatory`、`article_186_mandatory`、`article_187_mandatory`），其余条文仅在合同没有约定或者没有不同约定时适用（`default_rule_displaced_by_contract`、`default_rule_applies_without_different_agreement`），第 196 条亦属补充性规定（`article_196_default_only`）；强制条款不因约定而失效（`mandatory_rule_overrides_contract`）。

第一百八十一条的财产以「非永久地和非有意地依附于岸线」为要件（`isSalvageProperty`），永久依附或者有意依附均被排除；有风险的运费计入财产（`freightAtRiskIncluded`）。救助款项分救助报酬、酬金、补偿三类（`salvagePaymentKinds`，长度 3）。第一百八十二条排除已经就位、从事海底矿物资源勘探、开发或者生产的固定式、浮动式平台和移动式近海钻井装置（`excludedInstallations` 长度 3，`installationExcluded`）。第一百八十三条船长在「不严重危及本船和船上人员安全」时负有人命救助义务（`masterLifeSalvageDuty`）。

### 救助合同（第一百八十四、一百八十五条）

双方就海难救助达成协议即成立救助合同（`salvageContractFormed`）；遇险船舶的船长有权代表船舶所有人订立（`masterBindsShipowner`），船长或者船舶所有人有权代表船上财产所有人订立（`masterOrShipownerBindsCargoOwners`）。第一百八十五条两类撤销、变更事由（胁迫或者危险影响下订立且条款显失公平；救助款项明显过高或者过低于实际提供的救助服务）由 `salvageContractVoidable` 取析取，两类事由均不存在时不得撤销、变更（`ordinary_salvage_contract_not_voidable`）。

### 救助方与被救助方的义务（第一百八十六、一百八十七条）

第一百八十六条救助方四项义务（应有的谨慎、防止或者减少生态环境损害、合理需要时寻求其他救助方、接受合理要求）由 `salvorDuties` 枚举、`salvorDutiesOk` 取合取；第（四）项但书把「要求不合理」单列为 `unreasonableRequestLeavesRewardIntact`，要求不合理时原救助方救助报酬不受影响。第一百八十七条被救助方三项义务（通力合作、防止或者减少生态环境损害、获救财产送至安全地点时及时接受合理移交要求）由 `salveeDuties` 枚举、`salveeDutiesOk` 取合取。

### 无效果无报酬（第一百八十八条）

`effectAchieved salvedValue := decide (0 < salvedValue)`，以**获救价值大于零**为「取得效果」的判据：全部获救与部分获救只要获救价值为正即属有效果（`partial_effect_is_effect`），获救价值为零则未取得效果（`no_effect_when_no_value`、`effect_achieved_iff_positive_value`）。取得效果的救助方有权获得救助报酬（`rewardEntitlement`、`effective_salvage_entitled`）；未取得效果的，除第一百九十一条或者其他法律另有规定外无权获得救助款项（`salvagePaymentEntitlement`、`no_effect_without_exception_no_payment`）。请求权的例外入口由 `no_effect_with_exception_still_entitled` 显式保留。

### 确定报酬的十项因素与报酬上限（第一百八十九条）

第一款十项因素由 `salvageFactors` 枚举（长度 10），属外部裁量输入。第二款「救助报酬不得超过船舶和其他财产的获救价值」由 `rewardCap reward salvedValue = min reward salvedValue` 建模：`reward_cap_le_salved_value` 证明约束后的报酬恒不超过获救价值；未超过的维持原额（`reward_within_cap_unchanged`），超过的被削减到获救价值（`reward_above_cap_reduced_to_salved_value`）；获救价值为零则上限为零（`zero_salved_value_zero_reward`）；上限不抬高低于获救价值的报酬（`reward_cap_never_exceeds_claim`）。

### 获救价值的扣除与排除（第一百九十条）

`salvedValue gross deductions = gross - deductions`，扣除总额为税款、检验检疫费用与卸载、保管、估价、出卖费用之和（`totalDeductions`）；获救价值不超过获救后的估计价值或者实际出卖收入（`salved_value_le_gross`），扣除越多获救价值越低（`more_deductions_less_salved_value`）。第二款排除船员私人物品与旅客自带行李（`includedInSalvedValue`）。

### 特别补偿（第一百九十一条）

特别补偿的三档比例由 `specialCompPercent` 固定：基础档 100%、取得防止或者减少生态环境损害效果档 130%、法院或者仲裁机构裁量上限档 200%；`specialCompensation expense tier = expense * specialCompPercent tier / 100`。定理：基础档等于救助费用（`base_special_comp_equals_expense`）；裁量上限为费用的两倍（`court_maximum_is_twice_expense`）；基础档 ≤ 环境效果档 ≤ 裁量上限（`base_within_environment_effect`、`environment_effect_within_court_maximum`）；运费 1000 时三档分别为 1000、1300、2000（`special_comp_tier_example`）。

第一百九十一条第四款的差额支付由 `specialCompPayment` 刻画：报酬不低于特别补偿的不支付（`special_comp_only_when_exceeds_reward`），低于时支付差额（`special_comp_payment_is_difference`），支付额不超过特别补偿本身（`special_comp_payment_le_special`）。取得效果时救助款项等于救助报酬与特别补偿的较大者（`total_payment_equals_max_with_effect`），至少等于救助报酬（`effective_payment_at_least_reward`）。

**与无效果无报酬的边界**：未取得效果、也不属特别补偿时，救助款项仅剩特别补偿（`no_effect_payment_only_special`）；无效果但属生态环境损害危险救助的，仍可获得相当于救助费用的特别补偿（`environmental_salvage_no_effect_pays_expense`），这是对「无效果无报酬」的法定反转。第五款救助方过失可以全部或者部分剥夺特别补偿（`specialCompAfterFault`：`salvor_fault_may_reduce_special_comp`、`salvor_fault_may_forfeit_all_special_comp`、`no_fault_special_comp_intact`）；第六款船东对其它被救助方的追偿权不受影响（`owner_keeps_recourse_right`）。

### 报酬的承担与多个救助方（第一百九十二、一百九十三条）

第一百九十二条按获救价值比例承担：`apportionByValue` 复用 `proRataNumerator`，`apportion_by_value_conserves` 证明各所有人承担的分子之和等于报酬 × 全部获救价值；`valueShare` 给出单人份额的整数表达，算例 100 报酬 / 200 与 800 获救价值分别为 20 与 80 且合计 100（`value_share_200_of_1000`、`value_share_800_of_1000`、`value_shares_sum_to_reward`）。第一百九十三条多个救助方的报酬协商确定，协商不成由法院起诉或者协议仲裁（`multiSalvorReward`、`agreed_multi_salvor_reward_controls`、`no_agreement_court_or_arbitration`）。

### 人命救助、无报酬事由与过失（第一百九十四至一百九十六条）

第一百九十四条：人命救助方对获救人员不得请求酬金（`lifeSalvageFromRescuedPersons = 0`），但可以取得救助款项的合理份额，份额不超过该项救助款项（`lifeSalvageShare`、`life_salvage_share_capped_by_pool`），总额与份额为正时份额为正（`life_salvage_share_positive`）。第一百九十五条：正常履行拖航或者其他服务合同义务的救助无权获得款项，特殊劳务除外（`salvageEligibleByServiceBasis`）；不顾明确、合理拒绝仍救助的无权获得（`salvageEligibleAgainstRefusal`）。

第一百九十六条：因救助方过失致救助作业成为必需或更加困难，或者救助方有欺诈或其他不诚实行为的，应当取消或减少救助款项。本条依第一百八十条第三款属补充性规定（`article_196_default_only`）。`salvagePaymentAfterSalvorMisconduct` 将事由与外部决定 `SalvageMisconductDecision` 分开。无事由时，任何决定均返回 `some amount`（`no_salvor_misconduct_payment_intact`）。有事由时，`salvor_misconduct_decision_cases` 区分以下情形：

- 取消（`.cancel`）返回 `some 0`（`salvor_misconduct_cancel_zero`）。
- 减少（`.reduce reduction`）要求 `0 < reduction ≤ amount`，返回 `some (amount - reduction)`（`salvor_misconduct_partial_reduction`）。正减额小于原款时仍有余额（`salvor_misconduct_partial_reduction_leaves_balance`）。
- 零减额和超额减额均返回 `none`（`salvor_misconduct_zero_reduction_rejected`、`salvor_misconduct_excess_reduction_rejected`）。

`salvor_misconduct_payment_strictly_decreases` 证明：事由成立且原款为正时，任何有效结果均严格小于原款。原款 1000 时，减 300 得 700，取消得 0，无事由维持 1000（`salvor_misconduct_1000_700_0_example`）。有事由时，减 0 或 1001 无效，减 1000 得 0（`salvor_misconduct_reduction_boundaries`）。

### 担保、先行支付与拍卖（第一百九十七至一百九十九条）

第一百九十七条：被救助方根据救助方要求提供满意担保（`securityOnRequest`）；船东在交还货物前尽力使货主提供担保（`ownerBestEffortsForCargoSecurity`）；未提供满意担保且未经救助方同意的不得移走获救财产（`removalAllowed`：`removal_without_security_or_consent_prohibited`、`removal_with_security_allowed`、`removal_with_consent_allowed`）。第一百九十八条：先行支付后担保相应扣减（`remainingSecurity`、`interim_payment_reduces_security`、`more_interim_payment_less_security`）。

第一百九十九条：获救满九十日、未支付且未提供满意担保的，可申请法院裁定强制拍卖（`auctionEligible`、`auction_not_before_ninety_days`、`auction_at_ninety_days`、`no_auction_after_payment_or_security`）；无法保管、不易保管或者保管费用可能超过价值的可申请提前拍卖（`earlyAuctionEligible`）。拍卖价款先扣费用（`proceedsAfterCosts`），费用、救助款项与退还剩余之和守恒（`auction_proceeds_conserved`），剩余退还被救助方（`surplus_refunded_to_salvee`），不足部分可追偿（`auctionShortfall`、`salvor_recovers_shortfall`、`no_shortfall_when_proceeds_sufficient`）。自拍卖之日起满一年无人认领的归国家所有（`unclaimedYearElapsed`、`escheatsToState`、`escheat_not_before_one_year`、`escheat_after_one_year_unclaimed`、`claimed_property_not_escheated`）。

### 同一所有人的船舶与国家主管机关（第二百、二百零一条）

同一船舶所有人的船舶之间的救助适用本章（`salvageEligibleByOwnership`、`same_owner_ships_salvage_covered`、`different_owner_ships_salvage_covered`）；国家有关主管机关从事或者控制的救助作业，救助方享受本章的权利和补偿（`stateAuthorityOperationCovered`、`state_authority_salvage_covered`、`non_state_authority_operation_outside_article_201`）。

### 发现的待补解释空白（均不作立法技术瑕疵）

1. **第一百九十一条第二款「增加部分不得超过救助费用的百分之一百」的基数**：是全部增加相对 100% 基础合计不超过 100%（总上限 200%），还是在环境效果增加的 30% 之上进一步增加不超过 100%（合计 230%）。`specialCompensation` 采用 200% 读法；`cap_readings_differ` 证明两读法数值不同。
2. **第一百九十二条按获救价值比例承担的取整**：报酬 100、三个获救价值各为 1 时每人 33、合计 99，出现尾差（`apportion_rounding_shortfall`），条文未定取整口径。
3. **第一百九十九条「获救满九十日」的起算点**：自救助作业结束、财产到达或者交付起算，条文未明；`auction_start_date_readings_differ` 证明同一事实日在不同起算点下结论不同。
4. **第一百九十五条第（一）项「不属于履行上述义务的特殊劳务」的边界**：同一劳务是否落入特殊劳务的两种认定直接决定有无救助款项请求权（`special_service_classification_changes_eligibility`）。
5. **第一百九十四条「合理的份额」**：无计算公式，条文只要求「合理」；`lifeSalvageShare` 以不超过救助款项总额的份额模型记录，具体数额属裁量。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 适用范围、用语与排除（第一百八十至一百八十三条） | `salvage_scope_outside_waters`、`salvage_scope_not_vessel_or_property`、`military_or_government_craft_excluded`、`article_185_mandatory`、`article_186_mandatory`、`article_187_mandatory`、`default_rule_displaced_by_contract`、`default_rule_applies_without_different_agreement`、`mandatory_rule_overrides_contract` |
| 救助合同（第一百八十四、一百八十五条） | `ordinary_salvage_contract_not_voidable` |
| 无效果无报酬（第一百八十八条） | `partial_effect_is_effect`、`no_effect_when_no_value`、`effect_achieved_iff_positive_value`、`effective_salvage_entitled`、`no_effect_without_exception_no_payment`、`no_effect_with_exception_still_entitled` |
| 确定报酬的十项因素与报酬上限（第一百八十九条） | `reward_cap_le_salved_value`、`reward_within_cap_unchanged`、`reward_above_cap_reduced_to_salved_value`、`zero_salved_value_zero_reward`、`reward_cap_never_exceeds_claim` |
| 获救价值的扣除与排除（第一百九十条） | `salved_value_le_gross`、`more_deductions_less_salved_value` |
| 特别补偿（第一百九十一条） | `base_special_comp_equals_expense`、`court_maximum_is_twice_expense`、`base_within_environment_effect`、`environment_effect_within_court_maximum`、`special_comp_tier_example`、`special_comp_only_when_exceeds_reward`、`special_comp_payment_is_difference`、`special_comp_payment_le_special`、`total_payment_equals_max_with_effect`、`effective_payment_at_least_reward`、`no_effect_payment_only_special`、`environmental_salvage_no_effect_pays_expense`、`salvor_fault_may_reduce_special_comp`、`salvor_fault_may_forfeit_all_special_comp`、`no_fault_special_comp_intact`、`owner_keeps_recourse_right` |
| 报酬的承担与多个救助方（第一百九十二、一百九十三条） | `apportion_by_value_conserves`、`value_share_200_of_1000`、`value_share_800_of_1000`、`value_shares_sum_to_reward`、`agreed_multi_salvor_reward_controls`、`no_agreement_court_or_arbitration` |
| 人命救助、无报酬事由与过失（第一百九十四至一百九十六条） | `life_salvage_share_capped_by_pool`、`life_salvage_share_positive`、`article_196_default_only`、`no_salvor_misconduct_payment_intact`、`salvor_misconduct_cancel_zero`、`salvor_misconduct_zero_reduction_rejected`、`salvor_misconduct_partial_reduction`、`salvor_misconduct_partial_reduction_leaves_balance`、`salvor_misconduct_excess_reduction_rejected`、`salvor_misconduct_decision_cases`、`salvor_misconduct_payment_strictly_decreases`、`salvor_misconduct_reduction_boundaries`、`salvor_misconduct_1000_700_0_example` |
| 担保、先行支付与拍卖（第一百九十七至一百九十九条） | `removal_without_security_or_consent_prohibited`、`removal_with_security_allowed`、`removal_with_consent_allowed`、`interim_payment_reduces_security`、`more_interim_payment_less_security`、`auction_not_before_ninety_days`、`auction_at_ninety_days`、`no_auction_after_payment_or_security`、`auction_proceeds_conserved`、`surplus_refunded_to_salvee`、`salvor_recovers_shortfall`、`no_shortfall_when_proceeds_sufficient`、`escheat_not_before_one_year`、`escheat_after_one_year_unclaimed`、`claimed_property_not_escheated` |
| 同一所有人的船舶与国家主管机关（第二百、二百零一条） | `same_owner_ships_salvage_covered`、`different_owner_ships_salvage_covered`、`state_authority_salvage_covered`、`non_state_authority_operation_outside_article_201` |
| 发现的待补解释空白（均不作立法技术瑕疵） | `cap_readings_differ`、`apportion_rounding_shortfall`、`auction_start_date_readings_differ`、`special_service_classification_changes_eligibility` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeSalvage.lean` | `maritime_law` | 2025-10-28 | 第 180 至 201 条 | 146 |

主法源取第一百八十八条（无效果无报酬），其余二十一条以 `supporting` 登记；`moduleJudgments` 登记 56 项实质判断，`statuteModel` 的模型值即该元组，故法源与判断闭合于同一依赖闭包。

### 不建模的部分

已就位的海底矿物资源作业平台与移动式近海钻井装置由第一百八十二条排除；救助报酬与特别补偿的协商、诉讼、仲裁程序与证据规则不展开；第 189 条十项因素的具体权重、第 195 条特殊劳务的个案认定、第 191 条的救助费用核定属外部事实与裁量；第 199 条的一年以 365 日近似表示；海难救助与共同海损、船舶优先权之间的实体竞合不在本章展开。
