## 《海商法》海上旅客运输合同：承运人责任、旅客限额与行李规则

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimePassengerCarriage`。

本批落地 `MaritimePassengerCarriage.lean`，覆盖第五章（第一百零五至一百二十六条，
共 22 条）；模块 49 条定理，复用 `MaritimeCore` 的期间思路，并对照
`MaritimeCargoCarriage.exemptIn` 证明两章免责结构的差异。

### 责任基础：过错责任加两类过错推定，没有航海过失免责

第一百一十二条第一款以「承运人或者承运人的受雇人、代理人在受雇或者受委托的范围内的过错」
为责任要件；第二款把过错举证责任交给请求人，但排除第三款、第四款。第三款对
旅客人身伤亡、自带行李、旅客车辆所载行李，在船舶沉没、碰撞、搁浅、爆炸、火灾或者
船舶缺陷六类事故下推定承运人有过错（`presumedFault` 对前三类项目只认六类事故，
`presumedAccidents.length = 6` 由 `presumed_accident_categories_are_six` 证明）；
第四款对其他行李「无论因何种事故引起」一律推定，`other_luggage_presumed_regardless_of_cause`
证出其他行李在非列举原因下也被推定。`burdenOnClaimant` 证明推定外请求人举证
（`claimant_bears_burden_outside_presumption`），`establishesFault` 证明推定内承运人无须
证明过错即被认定有过错、提出相反证据才清除，范围外必须证明过错
（`presumption_establishes_fault_and_rebuttal_clears`）。

与第四章第五十二条不同，第五章没有独立的免责事由列表，也**没有航海过失免责**：
火灾在本章只是过错推定的触发事故之一，不是免责事由。`passengerExemptions` 列出
旅客过失、旅客故意、旅客健康原因三项；`no_nautical_fault_exemption_passenger_chapter`
对照 `MaritimeCargoCarriage.exemptIn false ExemptCause.nauticalFault = true`，证出国际货物
运输有航海过失免责而旅客运输的免责枚举中没有该项。第一百一十三条的减免规则由
`passengerFaultRelief`、`exemptedByPassenger` 承接：旅客故意对人身伤亡与行李损失均可
免责，健康原因只就人身伤亡免责（`passenger_intent_or_health_excuse`）。

### 旅客赔偿限额（第一百一十五条）与免赔额

限额以 0.01 计算单位（百分之一 SDR）的整数记录：

| 项目 | 条文限额 | 模块常量（0.01 SDR） |
|---|---:|---:|
| 旅客人身伤亡，每名旅客 | 175000 | 17500000 |
| 旅客自带行李，每名旅客 | 1800 | 180000 |
| 旅客车辆（含车载行李），每一车辆 | 10000 | 1000000 |
| 其他行李，每名旅客 | 2700 | 270000 |

`passenger_limits_values` 证出四个数值；`passenger_limits_strictly_ordered` 证出
自带行李 < 其他行李 < 车辆 < 人身伤亡。免赔额只允许对车辆与其他行李约定，上限分别为
300 与 135 计算单位（`deductible_caps_are_300_and_135`），自带行李与人身伤亡的
`deductibleCap` 为 0（`self_carried_luggage_has_no_deductible`）；超过上限一单位即不允许
（`deductible_above_cap_invalid_below_valid`）；`netOfDeductible` 证明扣除免赔额不会超过
损失（`deductible_never_increases_compensation`）。书面约定可以突破限额，
`writtenHigherLimit` 证明只能上调、不能下调（`written_agreement_never_lowers_limit`，
与第一百零八条第二项呼应）；`recoverWithinLimit` 证明赔偿不超过限额与实际损失
（`recovery_within_limit`）。第一百一十六条限额失权以自身故意或者轻率为限：
`intent_or_recklessness_forfeits_limit`、`each_party_forfeits_only_by_own_conduct` 证出
承运人限额只因承运人自身行为丧失、受雇人限额只因受雇人自身行为丧失。

### 合同、旅客义务与行李规则（第一百零五至一百一十四条、第一百一十七条）

- 第一百零五条：`passengerContractOk` 需要船舶适合、经海路运输、旅客支付票款三项
  （`passenger_contract_requires_all_three`）。
- 第一百零六条：`isPassenger` 把随船护送货物的人视为旅客的条件定为承运人同意
  （`goods_escort_requires_carrier_consent`）；`isLuggage` 排除活动物
  （`live_animals_excluded_from_luggage`）。
- 第一百零七条：`ticketVoucherRole` 登记为 `.evidence`（凭证），不是合同成立要件
  （`ticket_voucher_is_evidence_not_constitutive`）。
- 第一百零八条：`voidClauseKinds.length = 4`（`void_clause_kinds_are_four`），
  无效条款不影响其他条款（`void_clause_is_severable`）。
- 第一百零九条：`carriagePeriod` 为「在船 ∨（票价含接送 ∧ 接送航段 ∧ 不在港口设施）」；
  `port_facility_time_excluded`、`shuttle_leg_requires_fare_inclusion` 给出门槛；
  自带行李接收未交还时港口设施时间计入（`self_carried_custody_extends_to_port`），
  托运行李期间以交付为起点（`checked_luggage_period_requires_delivery`）。
- 第一百一十、一百一十一条：四种票务瑕疵均触发补票（`any_fare_irregularity_triggers_supplement`），
  离船以拒付为条件且不消灭票款请求权
  （`disembark_requires_refusal_and_claim_survives`），危险品可处置
  （`dangerous_goods_disposable`），处置免责而旅客对损害负责
  （`disposal_without_liability_and_passenger_bears_damage`）。
- 第一百一十四条：`valuablesCap` 证出无约定保管时为零、有约定受法定限额、书面约定更高时
  从更高数额（`valuables_agreement_controls_cap`）。
- 第一百一十七条：`inNoticeWindow` 采次日起算、含第十五日的闭区间口径
  （`fifteenth_day_timely_and_sixteenth_late`）；联合检查免书面通知
  （`joint_inspection_waives_written_notice`）；逾期未通知且无相反证据视为完好，
  有相反证据时不得视为完好（`late_notice_deems_intact_unless_contrary_evidence`）。

### 责任主体、连带与保险（第一百一十八至一百二十六条）

第一百一十八条：`chapterDefenceApplies` 对承运人本人不因请求人是否为合同方、请求权基础
是合同还是侵权而不同（`defence_ignores_claimant_and_basis`）；受雇人、代理人以行为在
受雇或者受委托范围内为条件（`servant_defence_follows_scope`）。第一百一十九条：
委托不减轻承运人对全程的责任（`delegation_does_not_reduce_carrier_liability`），承运人
对实际承运人过错负责（`carrier_answers_for_actual_carrier_fault`）。第一百二十条：
本章责任规定及于实际承运人及其受雇人、代理人
（`chapter_binds_actual_carrier_and_servants`）。第一百二十一条：特别协议对实际承运人
以书面明确同意为条件，对承运人始终有效（`special_agreement_consent_split`）。
第一百二十二条：连带责任以双方均负责为条件且对称
（`joint_liability_requires_both_and_is_symmetric`）。第一百二十三条：
`aggregateCap` 对全部请求总额封顶（`aggregate_cap_bounds_total`）。第一百二十四条：
相互追偿不受影响（`mutual_recourse_preserved`）。第一百二十五条：责任保险或者财务保证
二者择一（`insurance_or_guarantee_required`）。第一百二十六条：旅客有直接请求权，
承运人失权不剥夺保险人的限额利益（`direct_claim_and_insurer_limit_survive`）；保险人可以
以故意抗辩、可以援用除破产、清算外的理由（`insurer_defences_bifurcation`）。

### 解释空白

**保管贵重物品的限额档位未指明**：第一百一十四条第二款规定约定交由承运人保管的贵重物品
「依据本法第一百一十五条的规定承担赔偿责任」，但第一百一十五条按「人身伤亡／自带行李／
车辆（含车载行李）／其他行李」分档，交付保管的贵重物品归入自带行李（1800 计算单位）
还是其他行李（2700 计算单位），条文未明示。`deposited_valuables_limit_category_gap`
以两种归类的常量为参数证出其不相等，登记为待补解释空白，不作立法技术瑕疵。

### 与第十一章限额体系的关系

本模块不涉及第二百二十条。第一百一十五条是第五章按「每名旅客／每辆车」计算的
赔偿限额，第二百二十条是第十一章按「船舶证书载客定额 × 175000 计算单位」计算的事故
限额，两者适用关系以及第二百二十一条关于同一事故同时产生旅客人身伤亡与船员、第三人
人身伤亡时限额如何合并的已知口径分裂，属第十一章建模范围，本模块不越界登记。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 责任基础：过错责任加两类过错推定，没有航海过失免责 | `presumed_accident_categories_are_six`、`other_luggage_presumed_regardless_of_cause`、`claimant_bears_burden_outside_presumption`、`presumption_establishes_fault_and_rebuttal_clears`、`no_nautical_fault_exemption_passenger_chapter`、`passenger_intent_or_health_excuse` |
| 旅客赔偿限额（第一百一十五条）与免赔额 | `passenger_limits_values`、`passenger_limits_strictly_ordered`、`deductible_caps_are_300_and_135`、`self_carried_luggage_has_no_deductible`、`deductible_above_cap_invalid_below_valid`、`deductible_never_increases_compensation`、`written_agreement_never_lowers_limit`、`recovery_within_limit`、`intent_or_recklessness_forfeits_limit`、`each_party_forfeits_only_by_own_conduct` |
| 合同、旅客义务与行李规则（第一百零五至一百一十四条、第一百一十七条） | `passenger_contract_requires_all_three`、`goods_escort_requires_carrier_consent`、`live_animals_excluded_from_luggage`、`ticket_voucher_is_evidence_not_constitutive`、`void_clause_kinds_are_four`、`void_clause_is_severable`、`port_facility_time_excluded`、`shuttle_leg_requires_fare_inclusion`、`self_carried_custody_extends_to_port`、`checked_luggage_period_requires_delivery`、`any_fare_irregularity_triggers_supplement`、`disembark_requires_refusal_and_claim_survives`、`dangerous_goods_disposable`、`disposal_without_liability_and_passenger_bears_damage`、`valuables_agreement_controls_cap`、`fifteenth_day_timely_and_sixteenth_late`、`joint_inspection_waives_written_notice`、`late_notice_deems_intact_unless_contrary_evidence` |
| 责任主体、连带与保险（第一百一十八至一百二十六条） | `defence_ignores_claimant_and_basis`、`servant_defence_follows_scope`、`delegation_does_not_reduce_carrier_liability`、`carrier_answers_for_actual_carrier_fault`、`chapter_binds_actual_carrier_and_servants`、`special_agreement_consent_split`、`joint_liability_requires_both_and_is_symmetric`、`aggregate_cap_bounds_total`、`mutual_recourse_preserved`、`insurance_or_guarantee_required`、`direct_claim_and_insurer_limit_survive`、`insurer_defences_bifurcation` |
| 解释空白 | `deposited_valuables_limit_category_gap` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---:|
| `MaritimePassengerCarriage.lean` | `maritime_law` | 2025-10-28 | 第 105 至 126 条（22 条） | 49 |

主法源为第一百一十五条（`statuteText`），其余 21 条以 `supporting` 登记
（`statuteText105` 至 `statuteText114`、`statuteText116` 至 `statuteText126`，
逐字取自 `corpus/maritime_law.md`）。`moduleJudgments` 登记 56 项实质判断，
`statuteModel` 的模型值就是该元组，法源与判断闭合于同一依赖闭包。

### 不建模的部分

「适合」「轻率」「明知可能造成损害」等行为标准与事故原因、过错程度、受雇范围、
书面同意、相反证据的认定属外部事实；计算单位对人民币的换算不在本模块，复用
`MaritimeCore.sdrToRmbFen`；船舶物权与优先权、货物运输、海事赔偿责任限制分别属
`MaritimeShipSecurity`、`MaritimeCargoCarriage`、`MaritimeCargoDocuments` 与第十一章模块。
