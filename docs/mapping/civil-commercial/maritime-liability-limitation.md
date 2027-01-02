## 《海商法》第十一章海事赔偿责任限制：适格主体、分段吨位限额、旅客限额与第 221 条合并口径

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeLiabilityLimitation`。

第十一章（第二百一十三至第二百二十四条，12 条）落地 `MaritimeLiabilityLimitation.lean`（71 条定理），覆盖全部 12 条。

### 适格主体、第三人与失权（第 213 至 215 条、第 218 条）

`eligibleSubject` 记录船舶所有人、海难救助方可以限制赔偿责任；`chartererOperatorManagerAsOwner` 记录承租人、经营人、管理人适用有关船舶所有人的规定。`thirdPartyMayLimit` 把「请求向所有人、救助方之外的人员提出」与「所有人、救助方对该人员的行为、过错负有责任」合取：`third_party_may_limit_when_owner_liable` 证明所有人不负责任时该第三人不得限制。`insurerSharesLimit` 随被保险人的可限制性（`insurer_shares_insured_limit`）。第 218 条的失权由 `conductBarsLimitation` 以「故意或者明知可能造成损失而轻率」承载（`intentional_or_reckless_bars_limitation`）。

### 可限制请求清单与排除（第 216 条、第 217 条）

第 216 条第一款四项请求由 `LimitableClaim` 承载，`limitableClaimList` 是封闭清单：`limitable_claim_list_has_four` 证明恰为四项，`every_limitable_claim_listed` 证明四项穷尽列举；`claimKindListed` 给出成员判定。第二款把第四项涉及责任人以合同约定支付报酬的情形排除（`prevention_item_contracted_reward_excluded`），不涉及合同报酬的仍可限制（`prevention_item_without_contracted_reward`）。

第 217 条六项排除由 `ExcludedClaim` 承载，`excluded_claim_list_has_six` 与 `every_excluded_claim_listed` 证明六项封闭列举。`limitationApplies listed excluded barred` 把「在 216 条清单内」「不在 217 条排除项」「未落入 218 条失权」三者合取；`exclusion_overrides_listing` 证明排除项优先于可限制清单，`conduct_bar_overrides_listing` 证明失权优先。

### 吨位分段限额（第 219 条）

`personalInjuryTonnageLimit` 与 `nonPersonalInjuryTonnageLimit` 以计算单位（SDR）整数刻划累计式：300 至 500 总吨为基数 500000 与 250000，超过 500 总吨的部分按四段累加（人身 1000、800、600、400；非人身 500、400、300、200），每段用「`min (总吨 - 起算吨) 段宽`」截断。数值检验：`tonnage_limit_300_base`、`tonnage_limit_1500`（人身 1,500,000、非人身 750,000）、`tonnage_limit_2000`（2,000,000 / 1,000,000）、`tonnage_limit_2001`（2,000,800 / 1,000,400）、`tonnage_limit_30000`（24,400,000 / 12,200,000）、`tonnage_limit_70000`（48,400,000 / 24,200,000）。

**2 倍关系**：`personal_is_twice_non_personal` 证明对任意总吨位，人身伤亡限额恒为非人身伤亡限额的 2 倍（基数 500000 = 2 × 250000，四段斜率同时为 2 倍）。**单调与分段线性**：`personal_tonnage_monotone` 证明随吨位单调不减（由 `min_excess_monotone` 逐段组合），`non_personal_tonnage_monotone` 由 2 倍关系反推；`personal_linear_within_second_tier` 证明 2000 至 30000 总吨段内 `limit b = limit a + 800 * (b - a)`，段内为线性递增；`tonnage_limit_rises_with_tonnage` 在 500、2000、30000、70000、80000 各临界点检验严格递增。**跨段须累加**：`cumulative_segments_not_flat_tier` 证明 30000 总吨时以最高适用档 800 乘全吨位得 24,000,000，不等于逐段累加的 24,400,000。

**逐档精确一吨差分与跨档连续累加（复验补强）**：在实际两函数上分别证明每一档的精确差分。人身：`personal_exact_increment_below_500`（增 0）、`personal_exact_increment_500_to_2000`（增 1000）、`personal_exact_increment_2000_to_30000`（增 800）、`personal_exact_increment_30000_to_70000`（增 600）、`personal_exact_increment_above_70000`（增 400）；非人身对应 `non_personal_exact_increment_below_500`（增 0）、`non_personal_exact_increment_500_to_2000`（增 500）、`non_personal_exact_increment_2000_to_30000`（增 400）、`non_personal_exact_increment_30000_to_70000`（增 300）、`non_personal_exact_increment_above_70000`（增 200）。其中 `personal_exact_increment_above_70000` 与 `non_personal_exact_increment_above_70000` 对任意 `n ≥ 70000` 证明 `limit (n+1) = limit n + 400 / 200`，把最后两系数一起改错会直接证伪该定理。逐档闭式 `personal_limit_formula_to_500`、`personal_limit_formula_500_to_2000`、`personal_limit_formula_2000_to_30000`、`personal_limit_formula_30000_to_70000`、`personal_limit_formula_above_70000`（及对应的 `non_personal_limit_formula_*`）给出每档常数项为前面各档累计之和的线性式，显式体现跨档连续累加；`tonnage_limit_70001_exact` 固定 70001 总吨处人身 48,400,400、非人身 24,200,200 计算单位。

**救助方、港口设施与人身差额**：`salvorDeemedTonnage = 1500`，`non_ship_salvor_uses_1500_ton_limit` 证明非船舶救助方按 1500 总吨计算（1,500,000 / 750,000）；`portFacilityClaimPriority` 记录第 219 条第四项港口工程、港池、航道和助航设施损害请求优先于第二项其他请求受偿。`personalInjuryShortfall limit claims = claims - limit` 记录第 219 条第三项人身伤亡限额不足时的差额；`shortfall_zero_when_limit_covers` 与 `shortfall_joins_property_fund` 证明限额充足时差额为零、不足时差额为正并与非人身伤亡请求并列受偿。不满 300 总吨船舶与沿海作业船舶的限额由国务院交通运输主管部门制定，属授权立法，不赋值。

### 旅客限额及其与第 115 条的关系（第 220 条）

`passengerAccidentLimit capacity = 175000 * capacity` 记录按船舶证书规定的载客定额计算的旅客人身伤亡每次事故限额（`passenger_accident_limit_ten` 检验载客定额 10 人为 1,750,000）。`art115PerPassengerLimitSdr` 复用 `MaritimePassengerCarriage.personalInjuryLimit`（0.01 SDR 口径的每名旅客 175000）并除以 100 换算回整数计算单位（`art115_per_passenger_limit_is_175000`）。`passenger_limits_relation` 证明 `passengerAccidentLimit n = art115PerPassengerLimitSdr * n`：第 115 条是每名旅客的单项限额，第 220 条是同一事故按载客定额计算的总额限额；两者以同一 175000 计算单位为基准，满员时数值相等，但适用对象与请求结构不同。第 115 条已在 `MaritimePassengerCarriage` 建模，本模块不重复建。

### 第 221 条的口径分歧：待补解释空白（必登记项）

第 221 条规定第 219 条和第 220 条的限额适用于「同一特定事故引起的……请求的总额」，但同一事故同时产生旅客人身伤亡（第 220 条，175000 × 载客定额）与船员、第三人人身伤亡（第 219 条第一项，人身伤亡吨位限额）时，两笔限额是相加、取高还是分别适用，条文未明示。本模块并列三种读法：

- **相加**：`payableUnderAdd`，`min (combinedLimitAdd 人身吨位限额 旅客限额) (旅客请求 + 其他人员请求)`；
- **取高**：`payableUnderMax`，以 `max 人身吨位限额 旅客限额` 封顶请求总额；
- **分别适用**：`payableUnderSeparate`，旅客请求受第 220 条限额约束，其他人员请求受第 219 条第一项人身伤亡限额约束。

**反例数值**：取 1500 总吨（人身吨位限额 1,500,000 计算单位）、载客定额 10 人（旅客限额 1,750,000 计算单位）、旅客请求 1,800,000、其他人员请求 1,450,000。`art221_three_readings_differ` 证明相加读法受偿 3,250,000、取高读法受偿 1,750,000、分别适用读法受偿 3,200,000，三值两两不同。该口径分歧属解释空白，登记为待补解释空白，不作立法技术瑕疵处理。另以 `sameAccidentAggregate` 记录第 221 条「同一事故的请求总额」把向所有人、救助方及对其行为、过错负责任人员提出的请求合并（`art221_binds_total_claims_against_all_responsible`）。

### 责任限制基金、保全解除与抵销（第 222 至 224 条）

第 222 条：`fundAmount limit interest = limit + interest`，`fund_exceeds_limit_with_interest` 证明利息为正时基金高于限额；`fundDeemedByAllResponsible` 记录「任一责任人设立的基金认定为由所有责任人设立」的拟制（`fund_established_by_one_deemed_by_all`）。第 223 条：`propertyRightsBarred` 记录基金设立后请求人不得对责任人的任何财产行使权利（`fund_bars_rights_against_property`），`securityReleased` 记录已采取保全或者已提交担保时的解除与退还（`fund_releases_security`）。第 224 条：`setOffBalance` 记录双方请求的抵销余额，`limitAfterSetOff` 对差额适用限额；`setoff_limit_applies_to_net_difference` 证明限额只适用于差额，`setoff_changes_amount_under_limit` 给出数值——限额 750,000、请求 900,000、反请求 300,000 时，对总额封顶为 750,000，对差额仅 600,000；`setoff_equal_claims_zero` 证明相等金额抵销后余额为零。基金分配复用 `MaritimeCore.proRataNumerator` 与 `numerator_conserve`（`fund_distribution_numerators_conserve`）。

### 其他解释空白（均属解释空白，不作立法缺陷）

1. 第 222 条「自事故发生之日起至基金设立之日止的相应利息」只规定计息期间，未定利率与计息方法，属外部裁量与解释空白。
2. 第 219 条第三项人身伤亡差额与第四项港口设施请求的优先关系，条文以「在不影响第三项……的情况下」限定，差额与其他非人身请求的受偿顺位未细化，本模块只把差额作为并列受偿项记录。
3. 第 214 条「所有人、救助方对该人员的行为、过错负有责任」、第 218 条「明知可能造成损失而轻率」的认定标准属外部事实。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 适格主体、第三人与失权（第 213 至 215 条、第 218 条） | `third_party_may_limit_when_owner_liable`、`insurer_shares_insured_limit`、`intentional_or_reckless_bars_limitation` |
| 可限制请求清单与排除（第 216 条、第 217 条） | `limitable_claim_list_has_four`、`every_limitable_claim_listed`、`prevention_item_contracted_reward_excluded`、`prevention_item_without_contracted_reward`、`excluded_claim_list_has_six`、`every_excluded_claim_listed`、`exclusion_overrides_listing`、`conduct_bar_overrides_listing` |
| 吨位分段限额（第 219 条） | `tonnage_limit_300_base`、`tonnage_limit_1500`、`tonnage_limit_2000`、`tonnage_limit_2001`、`tonnage_limit_30000`、`tonnage_limit_70000`、`personal_is_twice_non_personal`、`personal_tonnage_monotone`、`min_excess_monotone`、`non_personal_tonnage_monotone`、`personal_linear_within_second_tier`、`tonnage_limit_rises_with_tonnage`、`cumulative_segments_not_flat_tier`、`personal_exact_increment_below_500`、`personal_exact_increment_500_to_2000`、`personal_exact_increment_2000_to_30000`、`personal_exact_increment_30000_to_70000`、`personal_exact_increment_above_70000`、`non_personal_exact_increment_below_500`、`non_personal_exact_increment_500_to_2000`、`non_personal_exact_increment_2000_to_30000`、`non_personal_exact_increment_30000_to_70000`、`non_personal_exact_increment_above_70000`、`personal_limit_formula_to_500`、`personal_limit_formula_500_to_2000`、`personal_limit_formula_2000_to_30000`、`personal_limit_formula_30000_to_70000`、`personal_limit_formula_above_70000`、`tonnage_limit_70001_exact`、`non_ship_salvor_uses_1500_ton_limit`、`shortfall_zero_when_limit_covers`、`shortfall_joins_property_fund` |
| 旅客限额及其与第 115 条的关系（第 220 条） | `passenger_accident_limit_ten`、`art115_per_passenger_limit_is_175000`、`passenger_limits_relation` |
| 第 221 条的口径分歧：待补解释空白（必登记项） | `art221_three_readings_differ`、`art221_binds_total_claims_against_all_responsible` |
| 责任限制基金、保全解除与抵销（第 222 至 224 条） | `fund_exceeds_limit_with_interest`、`fund_established_by_one_deemed_by_all`、`fund_bars_rights_against_property`、`fund_releases_security`、`setoff_limit_applies_to_net_difference`、`setoff_changes_amount_under_limit`、`setoff_equal_claims_zero`、`fund_distribution_numerators_conserve` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeLiabilityLimitation.lean` | `maritime_law` | 2025-10-28 | 第 213 至 224 条 | 71 |

主法源取第二百一十九条（吨位分段限额），其余十一条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 35 项实质判断，`statuteModel` 的模型值即该元组，故法源与判断闭合于同一依赖闭包。第 220 条与第 115 条的关系经 `MaritimePassengerCarriage.personalInjuryLimit` 复用换算；基金分配复用 `MaritimeCore.proRataNumerator` 与 `numerator_conserve`。

### 不建模的部分

第 219 条 300 总吨以下船舶与沿海作业船舶的限额（由国务院交通运输主管部门制定、报国务院批准后施行）不赋值；第 215 条保险关系、第 222 条利息的利率与计算、第 223 条保全与担保的具体程序、第 224 条抵销的诉讼程序不展开；第 213 条主体身份、第 214 条责任归属、第 216 条请求定性与第 218 条故意、轻率的认定属外部事实；第 221 条三读法并列呈现，不选取唯一解释。
