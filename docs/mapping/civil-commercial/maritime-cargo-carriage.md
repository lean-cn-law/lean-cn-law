## 《海商法》海上货物运输合同：承运人责任期间、双轨限额与总额封顶

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage`。

本批落地 `MaritimeCargoCarriage.lean`，覆盖第四章前三节（第四十三至七十二条，共 30 条）；
第四节至第八节（运输单证、电子运输记录、货物交付、变更解除、多式联运）归 `MaritimeCargoDocuments`。
模块 70 条定理，复用 `MaritimeCore` 的 `sdrToRmbFen` 与 `periodElapsed`，
不重建换算与期间代数。

### 第五十七条：双轨限额取高与临界点

第一款把限额写成两条轨道：每件（或者其他货运单位）666.67 计算单位，或者每千克毛重
2 计算单位，以其中较高者为准。计算单位以「百分之一计算单位」（0.01 SDR）的整数记录：
`centiSdrPerPiece = 66667`、`centiSdrPerKg = 200`；`pieceTrack = 66667 × 件数`、
`weightTrack = 200 × 毛重千克`、`cargoLimit = max (pieceTrack) (weightTrack)`。

定理 `cargo_limit_is_max_of_two_tracks`、`cargo_limit_is_one_of_two_tracks`（限额恰等于
两轨之一，不是折中）、`cargo_limit_monotone_pieces`、`cargo_limit_monotone_weight`
给出结构；`cargo_limit_rmb_monotone` 把换算接到第三百零六条（复用 `sdrToRmbFen` 后
整除 100 向下取整到分）。

**临界点**（`cargo_limit_scales_with_pieces` 先把公因子提出：n 件、每件 d 千克时
`cargoLimit n (n*d) = n × cargoLimitPerPiece d`，用辅助引理 `max_mul_right`）：

- `density_cutoff_piece_wins`：`d ≤ 333` ⇒ `cargoLimitPerPiece d = 66667`；
- `density_cutoff_weight_wins`：`334 ≤ d` ⇒ `cargoLimitPerPiece d = 200 × d`；
- `density_breakpoint_exact`：`cargoLimitPerPiece 333 = 66667`、`cargoLimitPerPiece 334 = 66800`
  且严格增大。

解 `200·d = 66667` 得 d = 333.335；在整数千克上临界落在 333 与 334 之间——每件 333
千克及以下按件计更高，334 千克及以上按公斤计更高，且与件数无关。

**集装箱件数认定（第二款）**：`containerPieces declaredInBill declaredPieces`——载明时
取载明件数（`container_declared_pieces_counted`），未载明时取 1（`container_undeclared_is_one_piece`）。
`container_declaration_sensitivity` 是离散反例：同一箱 500 件、每件 10 千克（毛重 5000 千克），
未载明按 1 件算得限额 `max(66667, 1000000) = 1000000`，载明 500 件得 `max(33333500, 1000000) =
33333500`，相差 33 倍。第三款另由 `undeclared_container_plus_appliance_two_units` 说明：
未载明且装运器具非承运人提供时，箱内货物一件加器具本身一件，共两件。

**但书**：`declaredValueOverride` 表示申报价值载明的取代法定限额（`declared_value_overrides_limit`、
`no_declaration_uses_default_limit`）。

### 第六十五条：总额封顶与合成顺序

第六十五条只给上限：「赔偿总额不得超过本法第五十七条或者第五十八条规定的限额」，是
请求人一侧的总限，与第六十四条责任主体一侧的连带并行不矛盾。两种合成顺序并列：

- `totalCapLast`（法条口径）：各请求人先受单项限额 `min c cap`，最后对全体总额封顶
  `min cap (Σ min c cap)`；
- `totalCapFirst`（对照口径）：先把总请求额封顶为 `min cap claims.sum`，再按该封顶额
  逐请求人取 min。

`total_cap_last_respects_cap`（甲 ≤ cap）与 `total_cap_last_le_cap_first`（甲 ≤ 乙）给出
一般关系；`cap_order_matters` 给出严格反例：限额 L > 0、两名请求人各请求 L，甲 = L、
乙 = 2L，**只有甲满足第六十五条的总额上限**。辅助引理 `min_step`、`mem_le_sum`、
`first_cap_map_eq`、`cap_first_eq` 完成乙的闭式化简。

**解释空白**：第六十五条没有规定总限额在多个请求人之间如何分配（不存在按比例规则）。
`splitWithinCap` 把限额任意切给第一人，`cap_does_not_determine_allocation` 证出
(0, cap) 与 (cap, 0) 这两种同样满足总额 ≤ cap 的分配互不相同——条文不给出唯一分配，
登记为待补解释空白，不当作立法技术瑕疵。

第六十六条由 `recourse_does_not_raise_external_cap` 承接：内部追偿不改变对外限额。

### 第四十七条：责任期间与第五十二条的免责结构

`Packing` 二分集装箱与非集装箱，`liabilityPeriod` 给出起止端点：集装箱「接收 → 交付」
（`container_period_from_receipt_to_delivery`），非集装箱「装船 → 卸船」
（`noncontainer_period_from_loading_to_discharge`）。`inLiabilityPeriod` 判定期内（两端皆含）。
离散反例 `period_depends_on_packing`：接收 0、装船 10、交付 20、卸船 30，取装船前时点 5，
集装箱装运在期间内、非集装箱装运在期间外。第二款由 `periodWithAgreement` 表示，协议
可扩张非集装箱期间至「接收 → 交付」（`agreement_expands_noncontainer`）。

第五十二条第一款十二项由 `ExemptCause` 枚举、`exemptCauses` 列表给出，`exemption_list_has_twelve`
证明恰为十二项。第二款：`exemptIn` 在国际运输全适用、国内运输剔除第一项与第二项
（`nautical_fault_and_fire_exempt_abroad_only`），其余十项国内国际皆适用
（`remaining_ten_causes_exempt_in_both`）。第三款：`burdenOnCarrier` 除火灾外由承运人举证
（`carrier_bears_burden_except_fire`、`fire_burden_not_on_carrier`）。

**免责列举是否封闭**：`twelfthCatchall` 把第十二项建成「非由于……过错造成」的一般无过错
条款（`twelfth_catchall_requires_no_fault`），文中没有「法律、行政法规规定的其他原因」式
的授权兜底——列举在项数上封闭（十二项），在实质要件上由「无过错」标准半开放。
第一项（航海过失）只列受雇人过错，没有承运人本人过错的但书；第二项（火灾）有但书。
`only_fire_has_carrier_fault_exception` 证出这一不对称，`fire_exemption_lost_on_carrier_fault`
给出火灾被承运人本人过错击破的后果。

第四十八条至第五十一条由 `dueDiligenceRequired`（国内航程中义务）、`deviationExcused`
（合理绕航）、`delayEstablished`（国际明确期限 / 国内合理期限）、`deemedLost`（复用
`periodElapsed` 的六十日拟制灭失）承接。第五十三条活动物双重证明（`live_animal_exemption_requires_both_proofs`）、
第五十四条舱面三通道与提单载明（`deck_carriage_lawful_iff`、`deck_exemption_requires_lawful_deck_carriage`、
`deck_agreement_without_bill_not_against_good_faith`）、第五十五条混合原因（`mixed_cause_limited_to_liable_share`）、
第五十六条实际价值与减省费用（`actual_value_two_valued`、`indemnity_never_exceeds_actual_value`）
同在模块内。

第五十九条至第六十六条由 `chapterDefenceApplies`（合同 / 侵权、合同方 / 非合同方一律适用）、
`servantDefence`（受雇范围内）、`limitAvailable` / `compensationWithLimit`（第六十条剥夺限额并
`liability_limit_stripping_changes_outcome` 给出严格反例）、`segmentExemptionEnforceable`
（区段免责须提单载明）、`chapterDutyApplies`（适用实际承运人）、`specialAgreementBindsActualCarrier`
（书面同意）、`jointLiability`（连带）承接。第六十七至七十二条为托运人责任：
`shipperDeliveryDuty`、`shipperMisstatementLiable`、`dangerNoticeComplete`、`dangerDisposalRight`、
`consentedCargoStillDisposable`、`gaSharingSurvivesDangerDisposal`、`freightOwedByConsignee`、
`shipperLiableForCarrierLoss`。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 第五十七条：双轨限额取高与临界点 | `cargo_limit_is_max_of_two_tracks`、`cargo_limit_is_one_of_two_tracks`、`cargo_limit_monotone_pieces`、`cargo_limit_monotone_weight`、`cargo_limit_rmb_monotone`、`cargo_limit_scales_with_pieces`、`max_mul_right`、`density_cutoff_piece_wins`、`density_cutoff_weight_wins`、`density_breakpoint_exact`、`container_declared_pieces_counted`、`container_undeclared_is_one_piece`、`container_declaration_sensitivity`、`undeclared_container_plus_appliance_two_units`、`declared_value_overrides_limit`、`no_declaration_uses_default_limit` |
| 第六十五条：总额封顶与合成顺序 | `total_cap_last_respects_cap`、`total_cap_last_le_cap_first`、`cap_order_matters`、`min_step`、`mem_le_sum`、`first_cap_map_eq`、`cap_first_eq`、`cap_does_not_determine_allocation`、`recourse_does_not_raise_external_cap` |
| 第四十七条：责任期间与第五十二条的免责结构 | `container_period_from_receipt_to_delivery`、`noncontainer_period_from_loading_to_discharge`、`period_depends_on_packing`、`agreement_expands_noncontainer`、`exemption_list_has_twelve`、`nautical_fault_and_fire_exempt_abroad_only`、`remaining_ten_causes_exempt_in_both`、`carrier_bears_burden_except_fire`、`fire_burden_not_on_carrier`、`twelfth_catchall_requires_no_fault`、`only_fire_has_carrier_fault_exception`、`fire_exemption_lost_on_carrier_fault`、`live_animal_exemption_requires_both_proofs`、`deck_carriage_lawful_iff`、`deck_exemption_requires_lawful_deck_carriage`、`deck_agreement_without_bill_not_against_good_faith`、`mixed_cause_limited_to_liable_share`、`actual_value_two_valued`、`indemnity_never_exceeds_actual_value`、`liability_limit_stripping_changes_outcome` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeCargoCarriage.lean` | `maritime_law` | 2025-10-28 | 第 43 至 72 条（30 条） | 70 |

主法源为第五十七条（`statuteText`），其余 29 条以 `supporting` 登记（`statuteText43` 至
`statuteText72`，逐字取自 `corpus/maritime_law.md`）。`moduleJudgments` 登记 59 项实质
判断，`statuteModel` 的模型值就是该元组，法源与判断闭合于同一依赖闭包。

### 不建模的部分

第四十八条至第五十条中被表述为行为标准的内容（「谨慎处理」「妥善」「合理」）不进入量化
模型，属外部事实；赔偿责任限制与船舶优先权、留置权、提单转让、电子运输记录、货物交付
程序与多式联运区段责任不属本模块覆盖范围（分别属 `MaritimeLiabilityLimitation`、
`MaritimeShipSecurity`、`MaritimeCargoDocuments` 等模块）。第六十五条的分配规则缺失
按解释空白登记，待司法解释或实施细则填补。
