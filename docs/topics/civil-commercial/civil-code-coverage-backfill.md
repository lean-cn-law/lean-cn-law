# 《民法典》既有定理覆盖登记补录

[English](../../en/topics/civil-commercial/civil-code-coverage-backfill.md) · [映射分片](../../mapping/civil-commercial/civil-code-coverage-backfill.md) · [覆盖登记](../../../data/semantic_coverage/civil-code-coverage-backfill.json)

从原先 54 个候选中保留 12 条，分别涉及期间、业主表决、清偿抵充、合同解除、建设工程和保管。28 个定理均来自既有模块。每条登记仅表示有相应命题的证明，完整条文、个案适用和法学判断仍需独立复核。

在本次基线 `4b6e7803b44d` 上，`python scripts/semantic_coverage.py --law-id cn_03_001 --json` 统计的已登记条文从 172 条增至 184 条，共 1260 条。未登记条文从 1088 条降至 1076 条。没有改动 Lean 源码。

## 期间规则的逐条复核

第 201 条改用排除起算日的对照算例。无效付款日期的处理不能证明起算规则。第 204 条改用例外成立、待核和排除三种情形。末日时刻证据欠缺不涉及例外的效力。

## 已登记或在途的 21 条

- [202](../../../corpus/civil_code_general.md#L807) · 已有按月、年计算末日的证明。约定日期原样返回不能检验对应日或月末。 [`periodEndMonths_agrees_with_addMonthsClamped`](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L63) · [`periodEndYears_agrees_with_addYearsClamped`](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L88)
- [203](../../../corpus/civil_code_general.md#L809) · 已有假日顺延证明。约定日期不受其他输入影响，无法说明顺延或截止时刻。 [`periodLastDayWithCalendar_sound_and_minimal`](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L170) · [`civil_art203_last_day_cutoff_clock`](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryTimePeriod.lean#L343)
- [621](../../../corpus/civil_code_contracts.md#L617) · 已有检验通知期限登记，本次不重复计数。 [`sale_inspection_missing_reasonable_never_timely`](../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriodExactPeriod.lean#L107)
- [#4559](https://github.com/lean-cn-law/lean-cn-law/pull/4559) (`fa3672cdaabd`) · [172](../../../corpus/civil_code_general.md#L637), [194](../../../corpus/civil_code_general.md#L757), [538](../../../corpus/civil_code_contracts.md#L329), [539](../../../corpus/civil_code_contracts.md#L331), [540](../../../corpus/civil_code_contracts.md#L333), [541](../../../corpus/civil_code_contracts.md#L335), [542](../../../corpus/civil_code_contracts.md#L337), [622](../../../corpus/civil_code_contracts.md#L623), [623](../../../corpus/civil_code_contracts.md#L627), [1135](../../../corpus/civil_code_succession.md#L99), [1138](../../../corpus/civil_code_succession.md#L105), [1154](../../../corpus/civil_code_succession.md#L169), [1199](../../../corpus/civil_code_tort.md#L115), [1200](../../../corpus/civil_code_tort.md#L117)
- [#4569](https://github.com/lean-cn-law/lean-cn-law/pull/4569) (`b089d08d3e57`) · [533](../../../corpus/civil_code_contracts.md#L311), [574](../../../corpus/civil_code_contracts.md#L481), [912](../../../corpus/civil_code_contracts.md#L1517), [1140](../../../corpus/civil_code_succession.md#L109)

按条号排除在途重叠，未将其他提案算作本批已登记条文。

## 另有 21 条原候选证据不足

下表说明原候选不能支持登记的原因。模块引用条文、定理公开且未使用，仅够生成待核清单。

| 条 | 原候选 | 未获证明的内容 |
| --- | --- | --- |
| [153](../../../corpus/civil_code_general.md#L569) | [`both_lending_acts_refuted`](../../../CnLaw/Semantics/CivilCommercial/Contracts/QualificationLending.lean#L488) | 否定出借行为不能证明违反强制性规定的效力。 |
| [285](../../../corpus/civil_code_property.md#L299) | [`both_yes_iff`](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyDelegation.lean#L62) | 双证据合取未表达管理人的职责。 |
| [465](../../../corpus/civil_code_contracts.md#L21) | [`actionsEvidence_eq`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationAgreement.lean#L665) | 行为证据未确定合同约束哪些人。 |
| [490](../../../corpus/civil_code_contracts.md#L127) | [`s1_committee_counterexamples`](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L315) | 第 939 条物业合同约束力算例未判断签章成立。 |
| [502](../../../corpus/civil_code_contracts.md#L179) | [`s1_developer_counterexamples`](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L297) | 第 939 条的约束力算例未确定生效时间。 |
| [509](../../../corpus/civil_code_contracts.md#L203) | [`assessment_in_scope`](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L838) | 结算模型的时际适用未判断全面履行。 |
| [543](../../../corpus/civil_code_contracts.md#L341) | [`adjustment_claim_recognized`](../../../CnLaw/Semantics/CivilCommercial/Contracts/FixedPriceAdjustment.lean#L733) | 识别调价请求未核双方变更合意。 |
| [567](../../../corpus/civil_code_contracts.md#L453) | [`before_exit_later`](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionHandover.lean#L591) | 退出时点的先后关系未核结算清理条款存续。 |
| [580](../../../corpus/civil_code_contracts.md#L497) | [`combined_negated`](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/ContractTemporalRemedies.lean#L101) | 过渡期救济模型的否定条件未核非金钱债务履行请求。 |
| [582](../../../corpus/civil_code_contracts.md#L509) | [`emergency_preserves_objection`](../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleQualityRemedies.lean#L111) | 紧急维修时保留异议未核瑕疵履行的救济选择。 |
| [620](../../../corpus/civil_code_contracts.md#L615) | [`art621_agreed_period_no_notice_deemed_conforming`](../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriod.lean#L420) | 第 621 条的未通知后果未直接核对检验义务。 |
| [752](../../../corpus/civil_code_contracts.md#L1035) | [`application_quotation_exact`](../../../CnLaw/Semantics/CivilCommercial/Contracts/FinanceLeaseTermination.lean#L246) | 租赁物估值引文未核欠租催告后的救济。 |
| [795](../../../corpus/civil_code_contracts.md#L1159) | [`bound_model_is_actual_assessment`](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L1260) | 模型与求值函数相等未核施工合同内容。 |
| [799](../../../corpus/civil_code_contracts.md#L1167) | [`court_ceiling_calendar_year`](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L906) | 鉴定期限的公历年上限未核竣工验收。 |
| [801](../../../corpus/civil_code_contracts.md#L1173) | [`advance_notice_never_positive`](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionRepairCosts.lean#L618) | 维修通知的否定结果未核无偿修理、返工请求。 |
| [806](../../../corpus/civil_code_contracts.md#L1183) | [`outside_temporal_scope`](../../../CnLaw/Semantics/CivilCommercial/Contracts/RetentionReturnStart.lean#L536) | 扣留模型的时间范围未核施工合同解除。 |
| [903](../../../corpus/civil_code_contracts.md#L1477) | [`notice_iff`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CustodyClaims.lean#L342) | 诉讼通知条件未核欠费留置。 |
| [922](../../../corpus/civil_code_contracts.md#L1539) | [`andF_yes_iff`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionDisposal.lean#L79) | 一般证据合取未核遵守或变更委托指示。 |
| [937](../../../corpus/civil_code_contracts.md#L1579) | [`s2_effect_counterexamples`](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L624) | 第 940 条提前终止算例未核物业服务合同定义。 |
| [960](../../../corpus/civil_code_contracts.md#L1661) | [`candidates_not_current`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionDisposal.lean#L492) | 候选解释状态未核参照适用委托合同规则。 |
| [1260](../../../corpus/civil_code_supplementary.md#L13) | [`amendment_reset_counterexamples`](../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyTemporal.lean#L491) | 衔接规则的日期反例未核施行和废止。 |
