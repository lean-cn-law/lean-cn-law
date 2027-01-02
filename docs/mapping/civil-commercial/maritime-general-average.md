## 《海商法》第十章共同海损：构成要件、三套金额公式与分摊守恒

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage`。

第十章（第二百零二至二百一十二条，11 条）落地 `MaritimeGeneralAverage.lean`（57 条定理），覆盖全部 11 条。

### 共同海损的构成与排除（第二百零二条）

构成要件由 `GeneralAverageAct` 的六个布尔要件承载：同一海上航程（`sameVoyage`）、共同危险（`commonDanger`）、为了共同安全（`commonSafetyPurpose`）、有意（`intentional`）、合理（`reasonable`）、直接造成（`directLoss`），`qualifiesAsGeneralAverage` 取六项合取。`general_average_requires_all_elements` 证明六项齐备时构成共同海损；`general_average_without_common_danger`、`general_average_without_direct_loss` 证明缺共同危险或者非直接损失时即不构成。

排除条款由 `excludedFromGeneralAverage` 取三项析取：迟延造成的损失（含船期损失、行市损失及其他间接损失）与污染物造成的损失、费用。`delay_loss_excluded`、`indirect_loss_excluded`、`pollution_loss_excluded` 分别证成各项排除。`allowable` 把构成要件与排除合取为可否列入的判据：`allowable_all_elements` 给出可以列入的情形，`excluded_loss_not_allowable` 证明迟延损失即使其他要件齐备也不得列入。

### 避难港费用与代替费用（第二百零三条、第二百零四条）

第二百零三条由 `portOfRefugeExpensesAllowable` 把「船舶损坏 + 为了安全完成本航程 + 必要修理」三要件合取，`port_of_refuge_expenses_allowable` 证明三要件齐备时列入，`port_of_refuge_requires_safe_completion`、`port_of_refuge_requires_repair` 证明缺少后两项之一即不列入；`portOfRefugeItems` 枚举港口费、船员工资给养、船舶所消耗的燃料物料、卸载储存重装搬移的损失费用四项（`port_of_refuge_items_count`）。

第二百零四条的代替费用上限由 `substitutedExpense additional original = min additional original` 建模：`substituted_expense_le_original` 证明列入共同海损的代替费用恒不超过被代替的共同海损特殊费用，`substituted_expense_le_additional` 证明也不超过实际额外费用；额外费用不超过被代替费用时按实际额列入（`substituted_expense_within_original_keeps_additional`），超过时截到被代替费用（`substituted_expense_exceeds_original_capped`）。`substitutionAllowed` 还要求被代替费用本身可以列为共同海损（`substitution_requires_allowable_original`）。

### 举证责任与过失（第二百零五条、第二百零六条）

第二百零五条由 `burdenOfProofOnClaimant` 记录提出分摊请求的一方承担举证责任（`claimant_bears_burden`），`allowableOnlyIfProven` 记录未经证明不得列入（`unproven_claim_not_allowable`）。第二百零六条：`gaContributionRightPreserved` 恒真，表示事故可能由一方过错造成不影响其要求分摊共同海损的权利（`contribution_right_survives_fault`）；`faultDefencesAvailable` 记录非过错方或者过错方可就此项过错提出赔偿请求或者进行抗辩（`fault_defence_available`）。

### 三套共同海损牺牲金额公式（第二百零七条）

- 船舶：`shipSacrificeByRepair repairCost newForOldDeduction = repairCost - newForOldDeduction`（实际支付的合理修理费减合理以新换旧的扣减额，`ship_sacrifice_repair_le_cost` 证明不超过修理费）；`shipSacrificeUnrepaired reasonableDepreciation estimatedRepair = min reasonableDepreciation estimatedRepair`（未修理的按合理贬值且不超过估计修理费，`ship_sacrifice_unrepaired_le_estimated_repair`）；`shipSacrificeTotalLoss soundValue nonGARepair damagedValue = soundValue - nonGARepair - damagedValue`（实际全损或者修理费超过修复后价值的余额法，`ship_sacrifice_total_loss_le_sound_value`）。
- 货物：`cargoSacrificeLost shippedValue insurance totalFreight savedFreight` 返回 `Option Nat`，把总运费 `totalFreight` 与因牺牲免付的运费 `savedFreight` 分开输入：仅当 `savedFreight ≤ totalFreight` 时返回 `some (shippedValue + insurance + (totalFreight - savedFreight))`。`cargo_sacrifice_lost_formula` 证明整个有效域上的公式；`cargo_sacrifice_lost_no_saved_freight`（免付为 0，得装船价加保险费加总运费）与 `cargo_sacrifice_lost_all_freight_saved`（免付等于总运费，得装船价加保险费）给出两端边界；`cargo_sacrifice_lost_amount_range` 给出值域界，`cargo_sacrifice_lost_antitone` 证明合法范围内随免付运费增加而不增。`savedFreight > totalFreight` 是越界输入（免付运费超过总运费），返回 `none` 拒绝（`cargo_sacrifice_lost_rejects_excess`），不以自然数截断掩盖。已预付且不可退的运费属于总运费，不因牺牲免付，不得与总运费抵销。算例：装船价 1000、保险费 50、总运费 100 时，免付 0、40、100 分别得 1150、1110、1050（`cargo_sacrifice_lost_examples`）；免付 101 或 1000 均得 `none`（`cargo_sacrifice_lost_excess_examples`）。`cargoSacrificeDamagedSold shippedValue insurance freight netProceeds = shippedValue + insurance + freight - netProceeds`（损坏并于协议前售出的差额法，`cargo_sacrifice_damaged_sold_le_gross` 证明不超过毛值）。
- 运费：`freightSacrifice freightLost operatingExpensesSaved = freightLost - operatingExpensesSaved`（`freight_sacrifice_le_freight_lost` 证明不超过运费损失；营运费用覆盖损失时为零，`freight_sacrifice_zero_when_expenses_cover`）。

### 三套共同海损分摊价值公式与分摊守恒（第二百零八条）

- 船舶：`shipContributoryBySound soundValue nonGALoss = soundValue - nonGALoss`（航程终止时完好价值减不属于共同海损的损失）；或 `shipContributoryByActual actualValue gaSacrifice = actualValue + gaSacrifice`（航程终止时实际价值加共同海损牺牲）。`ship_contributory_sound_le_sound`、`ship_contributory_actual_at_least_actual` 给出各自界。
- 货物：`cargoContributoryByShipped shippedValue insurance freight nonGALoss freightAtCarrierRisk = shippedValue + insurance + freight - nonGALoss - freightAtCarrierRisk`（装船时价值加保险费加运费，减不属于共同海损的损失和承运人承担风险的运费，`cargo_contributory_shipped_le_gross`）；或 `cargoContributoryBySale netProceeds gaSacrifice = netProceeds + gaSacrifice`（抵达目的港前售出的按出售净得加共同海损牺牲）。`passengerLuggageContributory = false`，`passenger_luggage_not_contributory` 证明旅客行李与私人物品不分摊。
- 运费：`freightContributory freightAtRiskAtEnd operatingExpensesAfterGA gaSacrifice = freightAtRiskAtEnd - operatingExpensesAfterGA + gaSacrifice`。

**分摊比例与守恒**：分摊比例 = 该方分摊价值 ÷ 分摊价值总额，分母为 `totalContributoryValue contributories = totalWeight contributories`（各分摊价值之和）。`contributionNumerators` 复用内核的 `proRataNumerator`，`contribution_numerators_sum` 证明各分摊方分子之和恒等于「牺牲总额 × 分摊价值总额」。`contributionAmount sacrificeTotal basis denominator = sacrificeTotal * basis / denominator`；`contribution_sum_eq_sacrifice_of_divides` 证明分摊价值总额整除牺牲总额时（`sacrificeTotal = totalWeight * k` 且分母为正），各分摊方分摊额之和恰等于共同海损牺牲总额。分母不等于零且整除时无取整尾差。

### 未申报、谎报与低报（第二百零九条）

`undeclaredCargoParticipates = true`：未申报或者谎报的货物应当参加共同海损分摊（`undeclared_cargo_participates`）；`undeclaredCargoSacrificeAllowable = false`：其遭受的特殊牺牲不得列入（`undeclared_cargo_sacrifice_excluded`）。`underdeclaredContributoryValue` 按实际价值分摊、`underdeclaredSacrificeBasis` 按申报价值计算牺牲，`underdeclared_actual_and_declared_basis` 证明两者成立。

### 利息、担保与理算规则（第二百一十至二百一十二条）

第二百一十条：`interestBearing isSpecialSacrifice isAdvance = isSpecialSacrifice || isAdvance`，`special_sacrifice_bears_interest`、`advance_bears_interest` 证明共同海损特殊牺牲与垫付的共同海损特殊费用均应计息。第二百一十一条：`securityRequired` 记录经利害关系人要求提供担保（`security_required_on_request`）；`depositCustodianIsAdjuster` 记录保证金交由海损理算机构以保管人名义存入银行（`deposit_in_adjuster_name`）；`finalLiabilityAfterSecurity finalShare deposit = finalShare`，`security_does_not_change_final_liability` 证明保证金的提供、使用或者退还均不改变最终分摊责任。第二百一十二条：`adjustmentRuleEffective` 记录合同约定的理算规则优先（`contract_rule_prevails`），`chapterRuleApplies` 记录合同未约定时适用本章（`chapter_rule_without_contract`），合同约定了理算规则的排除本章适用（`contract_rule_excludes_chapter`）。

### 发现的待补解释空白（均不作立法技术瑕疵）

1. **第二百零八条「受益方」与未获救货物的分摊**：条文以「受益方」限定分摊主体，但分摊价值公式未明文扣除已灭失而未获救的货物。`nonSalvedCargoContributes` 以 `true` 表示只有获救受益方分摊、`false` 表示按分摊价值公式参加；`non_salved_cargo_readings_differ` 证明两种读法对同一未获救货物给出相反结论。
2. **第二百零七条「合理的以新换旧的扣减额」**：只要求「合理」，无计算公式，属外部裁量。
3. **第二百一十条利息的利率、起算与截止**：条文只说应当计算利息，未定利率、计息期间与起算点。
4. **第二百零九条未申报、谎报、不正当低报的认定与举证**：认定标准与举证责任在第二百零五条一般规则之外如何衔接，条文未明。
5. **第二百零三条「其他特殊情况」的外延**：与「意外、牺牲」并列的兜底情形边界未明。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 共同海损的构成与排除（第二百零二条） | `general_average_requires_all_elements`、`general_average_without_common_danger`、`general_average_without_direct_loss`、`delay_loss_excluded`、`indirect_loss_excluded`、`pollution_loss_excluded`、`allowable_all_elements`、`excluded_loss_not_allowable` |
| 避难港费用与代替费用（第二百零三条、第二百零四条） | `port_of_refuge_expenses_allowable`、`port_of_refuge_requires_safe_completion`、`port_of_refuge_requires_repair`、`port_of_refuge_items_count`、`substituted_expense_le_original`、`substituted_expense_le_additional`、`substituted_expense_within_original_keeps_additional`、`substituted_expense_exceeds_original_capped`、`substitution_requires_allowable_original` |
| 举证责任与过失（第二百零五条、第二百零六条） | `claimant_bears_burden`、`unproven_claim_not_allowable`、`contribution_right_survives_fault`、`fault_defence_available` |
| 三套共同海损牺牲金额公式（第二百零七条） | `ship_sacrifice_repair_le_cost`、`ship_sacrifice_unrepaired_le_estimated_repair`、`ship_sacrifice_total_loss_le_sound_value`、`cargo_sacrifice_lost_formula`、`cargo_sacrifice_lost_rejects_excess`、`cargo_sacrifice_lost_no_saved_freight`、`cargo_sacrifice_lost_all_freight_saved`、`cargo_sacrifice_lost_amount_range`、`cargo_sacrifice_lost_antitone`、`cargo_sacrifice_lost_examples`、`cargo_sacrifice_lost_excess_examples`、`cargo_sacrifice_damaged_sold_le_gross`、`freight_sacrifice_le_freight_lost`、`freight_sacrifice_zero_when_expenses_cover` |
| 三套共同海损分摊价值公式与分摊守恒（第二百零八条） | `ship_contributory_sound_le_sound`、`ship_contributory_actual_at_least_actual`、`cargo_contributory_shipped_le_gross`、`passenger_luggage_not_contributory`、`contribution_numerators_sum`、`contribution_sum_eq_sacrifice_of_divides` |
| 未申报、谎报与低报（第二百零九条） | `undeclared_cargo_participates`、`undeclared_cargo_sacrifice_excluded`、`underdeclared_actual_and_declared_basis` |
| 利息、担保与理算规则（第二百一十至二百一十二条） | `special_sacrifice_bears_interest`、`advance_bears_interest`、`security_required_on_request`、`deposit_in_adjuster_name`、`security_does_not_change_final_liability`、`contract_rule_prevails`、`chapter_rule_without_contract`、`contract_rule_excludes_chapter` |
| 发现的待补解释空白（均不作立法技术瑕疵） | `non_salved_cargo_readings_differ` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeGeneralAverage.lean` | `maritime_law` | 2025-10-28 | 第 202 至 212 条 | 57 |

主法源取第二百零二条（共同海损定义与排除），其余十条以 `supporting` 登记；`moduleJudgments` 登记 39 项实质判断，`statuteModel` 的模型值即该元组，故法源与判断闭合于同一依赖闭包。分摊守恒复用 `MaritimeCore.proRataNumerator` 与 `numerator_conserve`。

### 不建模的部分

理算机构的具体理算程序、共同海损担保的具体会计处理、船舶保险与共同海损分摊的关系不展开；第 207 条以新换旧的扣减额、合理贬值、估计修理费等估值与合理判断，第 210 条的利率与计息期间，第 203 条的「其他特殊情况」，第 209 条未申报、谎报、低报的认定与举证，均属外部事实或者解释空白；第 208 条「受益方」与未获救货物的关系以两种读法登记为解释空白。分摊比例的非整除取整口径条文未定，本模块只证整除情形下的分割守恒与分子层面的精确恒等式。
