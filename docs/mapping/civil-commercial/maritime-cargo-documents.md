## 《海商法》海上货物运输合同：运输单证、货物交付、合同解除与多式联运

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments`。

本批落地 `MaritimeCargoDocuments.lean`，覆盖第四章第四节至第八节（第七十三至一百零四条，
共 32 条，含电子运输记录一节）；模块 136 条定理，复用 `MaritimeCore.periodElapsed`
（交付通知期间与留置物拍卖期间）与 `MaritimeCargoCarriage.cargoLimit`
（区段不能确定时的本章双轨限额），不重建期间与限额代数。

### 运输单证（第七十三至八十一条）

**第七十三条**签发义务：`billIssueDuty` 要求「承运人已接收或者装船 ∧ 托运人要求」；
`bill_issue_requires_request_and_receipt_or_loading`。签发人三分 `BillSigner`
（承运人、承运人授权的人、载货船舶船长），`signerBindsCarrier` 对三类均取真
（`all_bill_signers_bind_carrier`），`master_signature_equals_carrier_signature`
把船长签发与承运人签发视为同一效力。

**第七十四条**记载事项：`BillItem` 列举十一项，`billItems.length = 11`
（`bill_items_are_eleven`）。第八项只对多式联运提单增列：`requiredBillItemCount true = 11`、
`requiredBillItemCount false = 10`（`multimodal_bill_has_eleven_required_items`、
`general_bill_has_ten_required_items`）。第二款把缺项与提单性质脱钩：`billNatureOk` 只看
是否满足第四十四条第七项定义，`bill_valid_even_when_items_missing` 证出缺项仍有效、
`bill_invalid_when_definition_not_met` 证出定义不满足时记载完整也无效。**结论：列举在项数
上封闭为十一项（一般提单十项），在效力上开放——缺项不影响提单性质。**

**第七十五条**收货待运提单：`annotatedStage` 把加注船名与装船日期的收货待运提单
视为已装船提单（`annotated_received_bill_is_shipped_bill`、`unannotated_received_bill_stays_received`）。

**第七十六至七十八条**批注与证据：`reservationGrounds` 四项根据
（`reservation_grounds_are_four`）；`contraryEvidenceAdmitted` 为
`合法批注 ∨ 非善意第三人`，证出无批注时对善意第三人的反证被挡住
（`bare_bill_blocks_contrary_evidence_against_good_faith_third_party`）、有合法批注才可反证
（`reservation_admits_contrary_evidence_against_good_faith_third_party`）。第七十七条
`apparentConditionDeemedGood`：未批注表面状况视为良好（`no_apparent_annotation_deems_goods_good`）；
第七十八条 `billIsPrimaFacie`：无批注的提单是初步证据（`unreserved_bill_is_prima_facie`）。

**第七十九条**提单与合同的关系：`relationSource`——已签发提单时承运人与收货人、提单持有人
之间的权利义务按提单确定（`bill_governs_relations_when_issued`），未签发时适用本章
（`chapter_governs_relations_when_no_bill`）。第二款 `loadingChargeOwedByConsignee` 仅在提单
明确载明时取真（`consignee_loading_charge_not_owed_without_bill_statement`）。

**第八十、八十一条**转让：`transferMode` 三分——记名提单不得转让、指示提单背书转让、
不记名提单无需背书（`straight_bill_not_transferable`、`order_bill_transfer_by_endorsement`、
`bearer_bill_transfer_without_endorsement`）；`billTransferable` 与
`otherTransportDocumentTransferable = false`（第八十一条单证不得转让）。

### 电子运输记录（第八十二至八十六条）

第八十二条 `electronicRecordValid` 证明电子形式本身不影响效力
（`electronic_form_alone_does_not_negate_validity`，效力只取决于法定条件）。第八十三条
`eRecordUseAllowed` 要求双方协商一致（`e_record_use_requires_consensus`）。第八十四条
`eRecordRequirements` 四项（`e_record_has_four_requirements`），`eRecordMeetsRequirements`
为合取（`e_record_requirements_are_conjunctive`）。第八十五条
`negotiableExtraRequirements`：可转让电子运输记录还须有可转让性信息、转让程序与可靠控制
（`negotiable_record_needs_three_extras`）。第八十六条 `conversionAllowed` 要求承运人、
托运人、单证持有人三方一致并注明说明信息、内容一致
（`conversion_requires_consensus_annotation_and_consistency`），`conversionPreservesRights`
与 `originalInvalidAfterConversion` 承接权利不变与原件失效。

### 货物交付（第八十七至九十五条）

**第八十七条** `deliveryChannels` 五种情形（`delivery_channels_are_five`）；
`deliveryChannelFor` 把记名、指示、不记名提单分别接到记名收货人、被背书受让人、持有人，
指示提单经空白背书的也归入持有人（四组 `*_delivered_to_*` 定理）。

**第八十八条**通知期间：复用 `periodElapsed`。`inNoticeWindow delivery span day` 以交付日
之后第 1 日至第 span 日为窗口；`noticeWindowElapsed delivery span day` 即
`periodElapsed (delivery+1) span day`；`notice_in_window_iff` 证出「在窗口内 ⇔ 已过交付日 ∧
未届满」。`noticeSpan` 给出非集装箱 7 日、集装箱 15 日，`container_notice_window_covers_noncontainer`
证出十五日窗口覆盖七日窗口；边界由 `notice_first_day_is_after_delivery`（第 1 日在内）、
`notice_seventh_day_is_in_time`、`notice_eighth_day_is_late`、`container_notice_fifteenth_day_in_time`、
`container_notice_sixteenth_day_is_late`、`delivery_day_itself_is_not_in_notice_window` 定点验证。
第一款 `deliveryPrimaFacie`：未书面通知视为已按运输单证记载交付且状况良好的初步证据；
第三款 `writtenNoticeRequired`：联合检查或者检验的免通知（`joint_inspection_excuses_written_notice`）。

**第八十九条**迟延交付经济损失：`delayLossNoticeInTime` 复用同一窗口（60 日，
`delay_notice_sixtieth_day_is_in_time`、`delay_notice_sixtyfirst_day_is_late`）；
`delayLiability` 把六十日内通知设为责任前提。

**第九十、九十一条**检验：`inspectionCostBearer` 由要求方先付
（`inspection_fee_paid_by_requester`），`inspectionRecourse` 允许向责任方追偿；
`facilitationDuty` 为双方便利义务。

**第九十二条**通知等效：`noticeEffective` 把向承运人或实际承运人任一方的通知都取真
（`notice_to_actual_carrier_equals_notice_to_carrier`、`either_carrier_notice_is_effective`）。

**第九十三条**无人提货：`unclaimedCostBearer` 在「无人提取」与「收货人已行使权利但迟延、
拒绝提取」之间选择托运人或者收货人（两条对应定理）。

**第九十四条**留置：`lienAllowed` 要求未付清且无适当担保；`freightLienAllowed` 加入
「单证载明运费预付即不得就运费留置，收货人为托运人时例外」
（`prepaid_freight_blocks_lien_when_consignee_not_shipper`、
`prepaid_freight_lien_exception_when_consignee_is_shipper`），且预付声明不排除其他费用留置。

**第九十五条**拍卖与价款分配：`lienAuctionEligible` = 到达次日满 60 日无人提取 ∨
易腐烂变质 ∨ 费用可能超过价值，四条边界/提前拍卖定理给出具体判定；
`proceedsToCreditors`、`proceedsToShipper`、`shortfallFromShipper` 三个分配量，
`proceeds_split_conserves_auction_total` 证出清偿额加退还额为全部拍卖所得；
`shipper_receives_nothing_when_proceeds_insufficient`、
`shipper_receives_residual_after_creditors`、`carrier_shortfall_equal_claims_minus_proceeds`
分别对应不足、有余、追偿三种结论；`unclaimedSurplusToState` 以 12 个月近似一年，满一年
无人领取归国家所有。

### 合同的变更和解除（第九十六至九十九条）

**第九十六条**：`shipperInstructions` 四类请求（`shipper_has_four_instruction_rights`）；
`instructionAllowed` 要求责任期间内且已赔偿承运人损失；`carrierRefusalGrounds` 三项
（`carrier_has_three_refusal_grounds`）；`carrierMayRefuse` 要求把「预计损失」与「托运人未提供
担保」合取（`anticipated_loss_without_missing_security_is_not_refusal`），托运人未出示单证也
构成拒绝事由（`missing_transport_document_permits_refusal`）；`refusalNoticeRequired` 对应立即通知。

**第九十七条**托运人开航前解除：`shipperRescissionCharge` = 运费的一半 +（已装船时的）
装卸等费用；`rescissionCharge` 让合同另有约定优先。整数模型下 `shipperHalfFreight` 以整数
除法取整，`odd_freight_half_leaves_one_unit_unspecified` 暴露**解释空白**：运费以分为奇数
单位时条文未规定半步如何舍入。

**第九十八条**不可归责事由的相互解除：`mutualRescissionRight`、`freightRefunded`（全额退
还已付运费）、`mutualRescissionNoCompensation`（互不承担赔偿责任）、`documentReturnDuty`
（已签发运输单证退还承运人）。

**第九十九条**替代卸货：`dischargeFulfilsContract` 把约定目的港卸货与不可归责事由下在
目的港邻近安全港口卸载都视为已履行合同（`nearby_safe_port_discharge_deemed_performance`）。

### 多式联运（第一百至一百零四条）

**第一百条** `multimodalContract` 要求「包含海上运输 + 另一种运输方式」
（`multimodal_contract_requires_sea_and_another_mode`、`sea_plus_road_is_multimodal`、
`sea_alone_is_not_multimodal`、`land_only_is_not_multimodal`）；`multimodalOperator` 要求以本人
名义订立。**第一百零一条** `multimodalPeriod`（接收至交付）与 `MaritimeCargoCarriage`
的集装箱责任期间同端点（`multimodal_period_equals_container_window`），并覆盖非集装箱
「装船至卸船」时段（`multimodal_period_covers_noncontainer_window`）。**第一百零二条**
`operatorWholeRouteLiability` 对外全程负责，内部约定只约束区段承运人
（`internal_segment_agreement_does_not_alter_operator_liability`、
`internal_allocation_is_distinct_from_external_liability`）。

**第一百零三、一百零四条：区段限额拼装。** `Segment` 枚举海、路、铁、空四区段；
`SegmentLaw` 承载各区段法的 `cap` 与 `timeBar`（数值属外部事实）；`operativeCap` 在区段
确定时取区段法限额、区段不能确定时取本章 `cargoLimit` 双轨限额；`operativeTimeBar` 同理；
`multimodalRecovery = min 损失额 适用限额`。定理分三层：

1. 选择：`known_segment_uses_segment_law_cap`、`unknown_segment_uses_chapter_cap`、
   `unknown_segment_uses_chapter_dual_track_limit`（回到 `max (66667 × 件数) (200 × 毛重)`）、
   `known_segment_uses_segment_law_time_bar`、`unknown_segment_uses_chapter_time_bar`。
2. 分配：`segment_cap_binds_when_below_loss`、`full_recovery_when_loss_within_segment_cap`、
   `recovery_never_exceeds_loss`、`recovery_never_exceeds_applicable_cap`、
   `unknown_segment_recovery_uses_chapter_limit`。
3. **同一货物、不同区段、不同限额**：`same_loss_different_segment_recovery` 用示例区段法
   （海运限额 2、公路限额 5）对同一损失 4 得出赔偿 2 与 4；`unknown_segment_cap_may_fall_below_segment_cap`
   与 `unknown_segment_cap_may_exceed_segment_cap` 证出区段不能确定时的本章限额既可能低于
   大额区段限额，也可能高于小额区段限额——兜底规则与区段限额之间不存在单调关系。

**另一处解释空白**：`consignee_refusal_shortfall_allocations_overlap`
（第九十三条第二款与第九十五条第二款）证出收货人已行使权利但迟延、拒绝提货且拍卖所得
不足时，第九十三条把费用和风险归收货人、第九十五条把不足额追偿指向托运人，条文未规定
何者优先。登记为待补解释空白，不作立法技术瑕疵。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 运输单证（第七十三至八十一条） | `bill_issue_requires_request_and_receipt_or_loading`、`all_bill_signers_bind_carrier`、`master_signature_equals_carrier_signature`、`bill_items_are_eleven`、`multimodal_bill_has_eleven_required_items`、`general_bill_has_ten_required_items`、`bill_valid_even_when_items_missing`、`bill_invalid_when_definition_not_met`、`annotated_received_bill_is_shipped_bill`、`unannotated_received_bill_stays_received`、`reservation_grounds_are_four`、`bare_bill_blocks_contrary_evidence_against_good_faith_third_party`、`reservation_admits_contrary_evidence_against_good_faith_third_party`、`no_apparent_annotation_deems_goods_good`、`unreserved_bill_is_prima_facie`、`bill_governs_relations_when_issued`、`chapter_governs_relations_when_no_bill`、`consignee_loading_charge_not_owed_without_bill_statement`、`straight_bill_not_transferable`、`order_bill_transfer_by_endorsement`、`bearer_bill_transfer_without_endorsement` |
| 电子运输记录（第八十二至八十六条） | `electronic_form_alone_does_not_negate_validity`、`e_record_use_requires_consensus`、`e_record_has_four_requirements`、`e_record_requirements_are_conjunctive`、`negotiable_record_needs_three_extras`、`conversion_requires_consensus_annotation_and_consistency` |
| 货物交付（第八十七至九十五条） | `delivery_channels_are_five`、`notice_in_window_iff`、`container_notice_window_covers_noncontainer`、`notice_first_day_is_after_delivery`、`notice_seventh_day_is_in_time`、`notice_eighth_day_is_late`、`container_notice_fifteenth_day_in_time`、`container_notice_sixteenth_day_is_late`、`delivery_day_itself_is_not_in_notice_window`、`joint_inspection_excuses_written_notice`、`delay_notice_sixtieth_day_is_in_time`、`delay_notice_sixtyfirst_day_is_late`、`inspection_fee_paid_by_requester`、`notice_to_actual_carrier_equals_notice_to_carrier`、`either_carrier_notice_is_effective`、`prepaid_freight_blocks_lien_when_consignee_not_shipper`、`prepaid_freight_lien_exception_when_consignee_is_shipper`、`proceeds_split_conserves_auction_total`、`shipper_receives_nothing_when_proceeds_insufficient`、`shipper_receives_residual_after_creditors`、`carrier_shortfall_equal_claims_minus_proceeds` |
| 合同的变更和解除（第九十六至九十九条） | `shipper_has_four_instruction_rights`、`carrier_has_three_refusal_grounds`、`anticipated_loss_without_missing_security_is_not_refusal`、`missing_transport_document_permits_refusal`、`odd_freight_half_leaves_one_unit_unspecified`、`nearby_safe_port_discharge_deemed_performance` |
| 多式联运（第一百至一百零四条） | `multimodal_contract_requires_sea_and_another_mode`、`sea_plus_road_is_multimodal`、`sea_alone_is_not_multimodal`、`land_only_is_not_multimodal`、`multimodal_period_equals_container_window`、`multimodal_period_covers_noncontainer_window`、`internal_segment_agreement_does_not_alter_operator_liability`、`internal_allocation_is_distinct_from_external_liability`、`known_segment_uses_segment_law_cap`、`unknown_segment_uses_chapter_cap`、`unknown_segment_uses_chapter_dual_track_limit`、`known_segment_uses_segment_law_time_bar`、`unknown_segment_uses_chapter_time_bar`、`segment_cap_binds_when_below_loss`、`full_recovery_when_loss_within_segment_cap`、`recovery_never_exceeds_loss`、`recovery_never_exceeds_applicable_cap`、`unknown_segment_recovery_uses_chapter_limit`、`same_loss_different_segment_recovery`、`unknown_segment_cap_may_fall_below_segment_cap`、`unknown_segment_cap_may_exceed_segment_cap`、`consignee_refusal_shortfall_allocations_overlap` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---:|
| `MaritimeCargoDocuments.lean` | `maritime_law` | 2025-10-28 | 第 73 至 104 条（32 条） | 136 |

主法源为第一百零三条（`statuteText`），其余 31 条以 `supporting` 登记
（`statuteText73` 至 `statuteText102`、`statuteText104`，逐字取自 `corpus/maritime_law.md`）。
`moduleJudgments` 登记 71 项实质判断，`statuteModel` 的
模型值就是该元组，法源与判断闭合于同一依赖闭包。

### 不建模的部分

「合理」「及时」「客观条件」「易腐烂变质」等行为标准与事实认定不进入模型，属外部事实；
各运输区段的限额与时效数值由 `SegmentLaw` 参数给出，非本模块主张的数值；`exampleLaw` 与
`largeLaw` 仅为展示结构差异的示例，不是法律数值。
