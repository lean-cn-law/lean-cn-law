## 《海商法》第十二章船舶油污损害责任：严格责任、封闭免责、独立吨位限额与第 239 条合流

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeOilPollution`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeOilPollution`。

第十二章（第二百二十五至二百三十九条，15 条，2025 年修订新增整章）落地 `MaritimeOilPollution.lean`（81 条定理），覆盖全部 15 条。本章分三节：第一节一般规定（第 225 至 230 条）、第二节船舶油类污染损害责任（第 231 至 236 条）、第三节船舶燃油污染损害责任（第 237 至 239 条）。

### 适用范围与赔偿范围（第 225 条）

`withinChapterScope` 记录中华人民共和国管辖海域和与海相通的可航水域的适用范围。第 225 条第二款四项赔偿范围由 `OilDamageHead` 枚举（船舶之外的财产损害及收入损失、预防措施费用及损失、生态环境损害引起的收入损失、已采取或者将要采取合理恢复措施的费用）；`oilDamageHeadList` 为封闭清单，`oil_damage_head_list_has_four` 证明恰为四项，`every_oil_damage_head_listed` 证明四项穷尽列举。

### 严格责任、三项免责与受害人过错（第 226 条）

`ownerLiableForOilDamage` 对所有人有无过错均返回真，`owner_liable_regardless_of_fault` 证明这是**无过错严格责任**。

`OilExemptionGround` 枚举三项免责事由：「战争、武装冲突、恐怖活动或者不可抗拒的自然灾害」「第三人故意」「负责灯塔或者其他助航设备的管理部门，在执行职责时的疏忽，或者其他过错行为」。`exemption_ground_list_has_three` 证明清单恰为三项，`every_exemption_ground_listed` 证明穷尽所有事由——**封闭列举、无兜底条款**。`OilCausationProof`（已证明 `proved`／已排除 `refuted`／真伪不明 `unknown`）与 `OilCausationEvidence` 分别记录三项列举事由各自以及列举之外其他原因（如船方维护过失）的因果贡献证明状态。`oilDamageFullyAttributedTo ev g` 要求 `g` 的因果贡献已证明、另外两项列举事由与列举外其他原因**均已证明不成立**；`oilDamageFullyAttributed` 对封闭列举清单逐项核查；`oilAttributionFinding` 区分完全归因（`fullyAttributed g`）、共同致因（`concurrentCauses`）、仅列举外原因（`nonListedCauseOnly`）与证据不足（`insufficientEvidence`）。`ownerOilExemptionLocalConditions` 保留局部三要件合取（针对生态环境损害、已经及时采取合理措施、仍不能避免），最终免责判断 `ownerExemptFromOilLiability` 同时消费完全归因认定与局部三要件，缺证（`unknown`）不得报已免责：

- **充分且必要**：`owner_exempt_iff_full_attribution_and_local_conditions` 证明免责当且仅当损害被认定为完全由于某一列举事由造成且局部三要件全真；`owner_exempt_iff_finding_fully_attributed_and_local` 证明免责当且仅当归因审查结论为某一列举事由的完全归因且局部三要件全真；`exemption_implies_full_attribution`（必要）与 `full_attribution_and_local_conditions_imply_exemption`（充分）分列两个方向；`fully_attributed_requires_listed_cause_proved`、`fully_attributed_requires_other_cause_refuted`、`fully_attributed_requires_other_listed_causes_refuted` 证明完全归因的构成要求。
- **否定面**：`concurrent_causes_not_exempt`、`insufficient_evidence_not_exempt`、`non_listed_cause_only_not_exempt` 证明共同致因、证据不足、仅列举外原因不论局部三要件如何均不得免责；`exemption_implies_finding_fully_attributed` 证明免责为真时归因审查结论必为完全归因。
- **对照与反例**：`third_party_intent_sole_cause_exempt_but_concurrent_owner_fault_not_exempt` 固定评审对照——局部三要件输入同为真时，仅有第三人故意单独致害且其余原因均排除可依本款免责，第三人故意叠加船方维护过失（列举外其他原因已证明）属共同致因、不得免责；`third_party_intent_unknown_not_exempt` 与 `third_party_intent_with_unknown_other_cause_not_exempt` 证明所主张事由真伪不明或未能排除其他原因（证据不足）时不得免责；`war_and_third_party_intent_concurrent_not_exempt` 覆盖两项列举事由并存；`sole_non_listed_cause_not_exempt` 覆盖仅列举外原因；`every_listed_ground_can_ground_exemption` 证明三项列举事由各自单独致害且其余原因均排除时均可支持免责。
- 局部三要件仍分别为必要条件：`exemption_requires_ecological_damage`、`exemption_requires_timely_reasonable_measures`、`exemption_requires_unavoidable`。以上均为对判断函数的命题，未对任何个案作责任认定。

`VictimFaultDegree`（无过错、部分过错、全部过错）与 `victimFaultReducesLiability` 承载第 226 条第三款：损害全部或者部分因受害人过错造成的，可以全部或者部分免除对该受害人的责任（`victim_fault_full_or_partial_reduces`、`no_victim_fault_no_reduction`）。

### 独立吨位限额：`oilTonnageLimit`（第 233 条）

- **451 万**（`oilLimitBase = 4510000`）：5000 总吨**以下**船舶的每起事故限额基数；5000 至 5001 之间按 5000 总吨以下处理，超过 5000 总吨的部分每总吨增加 **631** 计算单位（`oilLimitPerTon`）。
- **8977 万**（`oilLimitCap = 89770000`）：任何情况下的**封顶值**；不是另一档限额。`oilTonnageLimit tons = min (4510000 + 631 * (tons - 5000)) 89770000`，以 `Nat` 截断减法对任意吨位定义。
- **封顶阈值**：`oil_limit_140118_below_cap`（140,118 总吨 → 89,769,458）与 `oil_limit_140119_cap`（140,119 总吨 → 89,770,000），并合为 `oil_limit_cap_threshold_is_tight` 证明 140,119 总吨是首个封顶吨位；`oil_limit_capped_from_threshold` 证明自此一律封顶。
- **单调与分段线性**：`oil_limit_monotone`；`oil_limit_linear_within_tier` 证明未封顶段 `limit b = limit a + 631 * (b - a)`；`oil_limit_at_or_below_threshold` 证明 5000 总吨以下恒为 4510000。`oilLimitRmbFen` 复用 `MaritimeCore.sdrToRmbFen`，`oil_limit_rmb_monotone` 经此换算保持单调。
- **与第 219 条一般限额是两套独立体系**：第 217 条第二项把第二节的油类污染损害请求排除在第十一章一般责任限制之外（`section_two_oil_claim_excluded_from_general_limit`）。`oil_limit_independent_of_general_limit` 给出数值对照：5000 总吨时油污限额 4,510,000 对一般非人身伤亡限额 2,200,000；140,119 总吨时 89,770,000 对 38,223,800；`general_limit_can_exceed_oil_cap` 证明 500,000 总吨时一般限额 110,200,000 已超过油污封顶值，两套限额各有计算式、不可相互替代。

### 失权与连带责任（第 227、228 条）

`ownerOilLimitationAvailable` 以故意或者明知可能造成损害而轻率为失权要件，`oil_limitation_bar_iff` 证明失权与可限制的对照。`jointAndSeveralOilLiability` 记录两艘及以上船舶对无法合理分开的损害承担连带责任（`two_or_more_ships_joint_liability`）；`liableOwnerOilCap` 对所有总吨位仍取 `oilTonnageLimit`，`joint_liability_keeps_oil_limitation` 证明连带责任不改变被索赔所有人的油污限额。

### 第二、三节范围、油类与燃油定义、免责人员（第 231、232、237、238 条）

`sectionTwoCoversBulkOilCarriage`（载运散装油类适用第二节）、`isSectionTwoOil`（持久性烃类矿物油，包括润滑油）、`sectionThreeCoversFuelOil`（第二节船舶的非持久性燃油、其他船舶的燃油，`section_three_covers_non_persistent_or_other_ship_fuel` 检验三种组合）、`isFuelOil`（作为船舶燃料的烃类矿物油，包括润滑油）、`fuelOilOwnerProvisionsApply`（所有人规定延伸至光船承租人、船舶经营人和船舶管理人，`fuel_oil_owner_provisions_extend_to_charterer_operator_manager`）。

第 232 条（第二节）与第 238 条（第三节）各六类免责人员由 `SectionTwoExemptPerson`、`SectionThreeExemptPerson` 枚举（第三节第三项为航次承租人或者定期承租人）；两个 `sectionTwoExemptPersonList`、`sectionThreeExemptPersonList` 为封闭清单，`section_two_exempt_person_list_has_six`、`every_section_two_exempt_person_listed`、`section_three_exempt_person_list_has_six`、`every_section_three_exempt_person_listed` 证明六项且穷尽。两节但书一致：`exemptPersonShielded` 把「在清单内」与「无本人故意或者轻率」合取，三个判定定理（`listed_person_without_own_intent_is_shielded`、`listed_person_with_own_intent_or_recklessness_bears_liability`、`unlisted_person_not_shielded`）固定例外。

### 第 239 条合流：`fuelOilLimitFusion`

`fuelOilLimitUsesChapter11` 证明燃油污染限额适用第十一章。第 239 条第二款规定同一事故的燃油污染损害与第 216 条其他可限制损害「在同一赔偿责任限额内」限制责任，即**合流**：`fuelOilPropertyLimit tons = nonPersonalInjuryTonnageLimit tons`（以非人身伤亡限额承载财产性燃油污染损害）、`fusedLimitPayout limit f o = min limit (f + o)`，`fuel_oil_and_other_claims_fuse_into_same_limit` 证明两类请求合并计算、超过限额时按限额受偿；`fuel_oil_claim_not_under_oil_tonnage_limit` 证明燃油污染不适用第 233 条油污独立限额（5000 总吨：一般限额 2,200,000 对油污限额 4,510,000）。**结论：燃油污染（第三节）并入第十一章第 219 条的一般限额体系，不进入第 233 条的油污独立限额。**

### 强制保险、直接诉权与保险人抗辩（第 229 条）

`ownerMustInsureOrGuarantee` 记录投保责任保险或者取得财务保证的义务；`directActionAgainstInsurer` 记录对责任保险人或者财务保证人的直接诉权（`direct_action_available`）；`insurerOilLiabilityCap` 按损害类型取第 233 条油污限额或者第 239 条（第十一章）限额，`insurer_liable_within_oil_or_fuel_limit` 证明保险人不超过两类限额；`insurerMayInvokeOilLimitation` 对所有人是否失权都返回真，`owner_lost_limitation_insurer_still_can_limit` 证明所有人失权不影响保险人援用限额。`insurerIntentDefence` 承载所有人故意抗辩（`insurer_intent_defence_requires_owner_intent`）；`OwnerDefenceReason` 三分中破产、清算不得援用（`insurer_cannot_invoke_bankruptcy_or_liquidation`），其他理由可以援用（`insurer_may_invoke_other_owner_defences`）。保险人以所有人的抗辩对抗第三人、又被明文排除破产、清算理由的结构，与《保险法》第五十六条重复保险的比例分摊路径有可比性。

### 责任限制基金与追偿（第 230、234 至 236 条）

`oilFundRequiredToInvokeLimitation` 记录援用第二节限额以设立基金为条件（`invoking_oil_limitation_requires_fund`）；`OilFundEstablisher`（所有人、保险人、财务保证人）与 `fundDeemedByAll` 记录任一责任人设立基金视为全体设立（`any_responsible_party_fund_deemed_by_all`）；`oilFundAmount limit interest = limit + interest` 与 `oil_fund_exceeds_limit`；`securityBarred` 记录基金设立且所有人有权限制时禁止保全（`fund_bars_security_when_owner_entitled`）；`subrogatedClaim = min paidAmount claimAmount` 与 `subrogation_limited_to_paid_amount` 承载分配前赔付的代位；`fundDistributionRank` 令预防措施费用与其他请求同一顺位（`prevention_measures_equal_standing`）；基金按比例分配复用 `MaritimeCore.proRataNumerator` 与 `numerator_conserve`（`oil_fund_distribution_numerators_conserve`）。`ownerRecourseAgainstThirdPartyPreserved` 记录第 230 条追偿权不受影响。

### 解释空白与建模边界

1. **待补解释空白**：第 229 条第二款括号「不超过本法第二百三十三条、第二百三十九条规定的赔偿责任限额」中，第 239 条本身仅转致第十一章而未指明人身伤亡限额与非人身伤亡限额如何在燃油污染请求中分配。本模块以非人身伤亡限额承载财产性燃油污染损害（`fuelOilPropertyLimit`），人身伤亡请求另受第 219 条第一项限额约束；此口径登记为解释空白。
2. 第 226 条「完全由于」的归因事实（三项列举事由各自及列举之外其他原因如船方维护过失的因果贡献，以及各命题已证明、已排除或真伪不明的证明状态）、「第三人故意」、「管理部门疏忽或者其他过错」、第 228 条「无法合理分开」、第 229 条「国家有关规定」等属外部事实或者授权立法，以 `OilCausationEvidence` 三值证明状态、布尔项或者外部输入记录；归因事实输入后由 `oilDamageFullyAttributed`／`oilAttributionFinding` 与 `ownerExemptFromOilLiability` 确定地消费，真伪不明按证据不足处理、不得免责。
3. 第 232、238 条人员身份、是否经所有人同意或者按照政府主管部门指令救助、是否「为船舶提供服务」属外部事实。
4. 第 235 条保全解除与担保退还程序、第 236 条代位权行使程序不展开；第 229 条国家油污损害赔偿基金制度只以「本章法源」存在，未数值化。
5. 金额以计算单位（SDR）整数记录；吨位以总吨整数记录，油污限额公式对任意自然数吨位定义，5000 总吨以下沿用基数只作函数完备化。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 适用范围与赔偿范围（第 225 条） | `oil_damage_head_list_has_four`、`every_oil_damage_head_listed` |
| 严格责任、三项免责与受害人过错（第 226 条） | `owner_liable_regardless_of_fault`、`exemption_ground_list_has_three`、`every_exemption_ground_listed`、`owner_exempt_iff_full_attribution_and_local_conditions`、`owner_exempt_iff_finding_fully_attributed_and_local`、`exemption_implies_full_attribution`、`full_attribution_and_local_conditions_imply_exemption`、`fully_attributed_requires_listed_cause_proved`、`fully_attributed_requires_other_cause_refuted`、`fully_attributed_requires_other_listed_causes_refuted`、`concurrent_causes_not_exempt`、`insufficient_evidence_not_exempt`、`non_listed_cause_only_not_exempt`、`exemption_implies_finding_fully_attributed`、`third_party_intent_sole_cause_exempt_but_concurrent_owner_fault_not_exempt`、`third_party_intent_unknown_not_exempt`、`third_party_intent_with_unknown_other_cause_not_exempt`、`war_and_third_party_intent_concurrent_not_exempt`、`sole_non_listed_cause_not_exempt`、`every_listed_ground_can_ground_exemption`、`exemption_requires_ecological_damage`、`exemption_requires_timely_reasonable_measures`、`exemption_requires_unavoidable`、`victim_fault_full_or_partial_reduces`、`no_victim_fault_no_reduction` |
| 独立吨位限额：`oilTonnageLimit`（第 233 条） | `oil_limit_140118_below_cap`、`oil_limit_140119_cap`、`oil_limit_cap_threshold_is_tight`、`oil_limit_capped_from_threshold`、`oil_limit_monotone`、`oil_limit_linear_within_tier`、`oil_limit_at_or_below_threshold`、`oil_limit_rmb_monotone`、`section_two_oil_claim_excluded_from_general_limit`、`oil_limit_independent_of_general_limit`、`general_limit_can_exceed_oil_cap` |
| 失权与连带责任（第 227、228 条） | `oil_limitation_bar_iff`、`two_or_more_ships_joint_liability`、`joint_liability_keeps_oil_limitation` |
| 第二、三节范围、油类与燃油定义、免责人员（第 231、232、237、238 条） | `section_three_covers_non_persistent_or_other_ship_fuel`、`fuel_oil_owner_provisions_extend_to_charterer_operator_manager`、`section_two_exempt_person_list_has_six`、`every_section_two_exempt_person_listed`、`section_three_exempt_person_list_has_six`、`every_section_three_exempt_person_listed`、`listed_person_without_own_intent_is_shielded`、`listed_person_with_own_intent_or_recklessness_bears_liability`、`unlisted_person_not_shielded` |
| 第 239 条合流：`fuelOilLimitFusion` | `fuel_oil_and_other_claims_fuse_into_same_limit`、`fuel_oil_claim_not_under_oil_tonnage_limit` |
| 强制保险、直接诉权与保险人抗辩（第 229 条） | `direct_action_available`、`insurer_liable_within_oil_or_fuel_limit`、`owner_lost_limitation_insurer_still_can_limit`、`insurer_intent_defence_requires_owner_intent`、`insurer_cannot_invoke_bankruptcy_or_liquidation`、`insurer_may_invoke_other_owner_defences` |
| 责任限制基金与追偿（第 230、234 至 236 条） | `invoking_oil_limitation_requires_fund`、`any_responsible_party_fund_deemed_by_all`、`oil_fund_exceeds_limit`、`fund_bars_security_when_owner_entitled`、`subrogation_limited_to_paid_amount`、`prevention_measures_equal_standing`、`oil_fund_distribution_numerators_conserve` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeOilPollution.lean` | `maritime_law` | 2025-10-28 | 第 225 至 239 条 | 81 |

主法源取第二百三十三条（油污损害独立吨位限额），其余十四条以 `relatedProvision` 登记于 `statuteModel.supporting`；`moduleJudgments` 登记 48 项实质判断（全部 48 个实质 `@[legal_model]` 定义均在元组中），模型值即该元组，故法源与判断闭合于同一依赖闭包。`statuteText` 等 15 段引文逐字取自 `corpus/maritime_law.md`。
