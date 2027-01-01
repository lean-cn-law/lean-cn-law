# Civil Code existing-theorem coverage backfill

[中文](../../../topics/civil-commercial/civil-code-coverage-backfill.md) · [Mapping shard](../../mapping/civil-commercial/civil-code-coverage-backfill.md) · [Coverage registration](../../../../data/semantic_coverage/civil-code-coverage-backfill.json)

Of 54 original candidates, 12 are retained for periods, owners’ votes, allocation of payments, termination, construction and custody. The 28 theorems come from existing modules. Each entry documents a specific proposition. Full article coverage, application to cases and legal conclusions require independent review.

At base `4b6e7803b44d`, `python scripts/semantic_coverage.py --law-id cn_03_001 --json` counts 172 registered articles before and 184 after, out of 1,260. Unregistered articles decrease from 1,088 to 1,076. Lean sources are unchanged.

## Review of the period rules

Article 201 now uses contrasting start-day examples. Rejecting an invalid payment date cannot show how counting starts. Article 204 compares an established, pending and refuted exception. A missing cutoff time says nothing about the validity of an exception.

## 21 articles already registered or under review

- [202](../../../../corpus/civil_code_general.md#L807) · Month and year calculations already have proofs. Returning an agreed date cannot test the corresponding day or month end. [`periodEndMonths_agrees_with_addMonthsClamped`](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L63) · [`periodEndYears_agrees_with_addYearsClamped`](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L88)
- [203](../../../../corpus/civil_code_general.md#L809) · Holiday adjustment already has a proof. Independence of an agreed date tests neither adjustment nor the cutoff clock. [`periodLastDayWithCalendar_sound_and_minimal`](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryHolidayCalendarBridge.lean#L170) · [`civil_art203_last_day_cutoff_clock`](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryTimePeriod.lean#L343)
- [621](../../../../corpus/civil_code_contracts.md#L617) · Inspection notice periods already have an entry and contribute no new article here. [`sale_inspection_missing_reasonable_never_timely`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriodExactPeriod.lean#L107)
- [#4559](https://github.com/lean-cn-law/lean-cn-law/pull/4559) (`fa3672cdaabd`) · [172](../../../../corpus/civil_code_general.md#L637), [194](../../../../corpus/civil_code_general.md#L757), [538](../../../../corpus/civil_code_contracts.md#L329), [539](../../../../corpus/civil_code_contracts.md#L331), [540](../../../../corpus/civil_code_contracts.md#L333), [541](../../../../corpus/civil_code_contracts.md#L335), [542](../../../../corpus/civil_code_contracts.md#L337), [622](../../../../corpus/civil_code_contracts.md#L623), [623](../../../../corpus/civil_code_contracts.md#L627), [1135](../../../../corpus/civil_code_succession.md#L99), [1138](../../../../corpus/civil_code_succession.md#L105), [1154](../../../../corpus/civil_code_succession.md#L169), [1199](../../../../corpus/civil_code_tort.md#L115), [1200](../../../../corpus/civil_code_tort.md#L117)
- [#4569](https://github.com/lean-cn-law/lean-cn-law/pull/4569) (`b089d08d3e57`) · [533](../../../../corpus/civil_code_contracts.md#L311), [574](../../../../corpus/civil_code_contracts.md#L481), [912](../../../../corpus/civil_code_contracts.md#L1517), [1140](../../../../corpus/civil_code_succession.md#L109)

Articles shared with the two proposals are excluded by number. They contribute nothing to this batch.

## 21 other candidates with insufficient evidence

Each reason concerns the original suggestion. A source reference and an unused public theorem support discovery only.

| Article | Original candidate | Gap |
| --- | --- | --- |
| [153](../../../../corpus/civil_code_general.md#L569) | [`both_lending_acts_refuted`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/QualificationLending.lean#L488) | Refuting lending acts does not establish the effect of violating a mandatory rule. |
| [285](../../../../corpus/civil_code_property.md#L299) | [`both_yes_iff`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyDelegation.lean#L62) | A conjunction of evidence omits management duties. |
| [465](../../../../corpus/civil_code_contracts.md#L21) | [`actionsEvidence_eq`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationAgreement.lean#L665) | Action evidence leaves the parties bound by the contract open. |
| [490](../../../../corpus/civil_code_contracts.md#L127) | [`s1_committee_counterexamples`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L315) | A property-service example under Article 939 omits formation by signature or seal. |
| [502](../../../../corpus/civil_code_contracts.md#L179) | [`s1_developer_counterexamples`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L297) | An Article 939 example leaves the time of effectiveness open. |
| [509](../../../../corpus/civil_code_contracts.md#L203) | [`assessment_in_scope`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L838) | Temporal scope for settlement leaves full performance open. |
| [543](../../../../corpus/civil_code_contracts.md#L341) | [`adjustment_claim_recognized`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FixedPriceAdjustment.lean#L733) | Recognizing a price claim leaves mutual assent to amendment open. |
| [567](../../../../corpus/civil_code_contracts.md#L453) | [`before_exit_later`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionHandover.lean#L591) | Comparing exit dates leaves survival of settlement clauses open. |
| [580](../../../../corpus/civil_code_contracts.md#L497) | [`combined_negated`](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/ContractTemporalRemedies.lean#L101) | A transitional remedy result omits the claim for nonmonetary performance. |
| [582](../../../../corpus/civil_code_contracts.md#L509) | [`emergency_preserves_objection`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleQualityRemedies.lean#L111) | Preserving an emergency repair objection omits the choice of remedies for defects. |
| [620](../../../../corpus/civil_code_contracts.md#L615) | [`art621_agreed_period_no_notice_deemed_conforming`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleInspectionPeriod.lean#L420) | Article 621 notice consequences do not test the inspection duty. |
| [752](../../../../corpus/civil_code_contracts.md#L1035) | [`application_quotation_exact`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FinanceLeaseTermination.lean#L246) | A valuation quotation omits remedies after a demand for overdue rent. |
| [795](../../../../corpus/civil_code_contracts.md#L1159) | [`bound_model_is_actual_assessment`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L1260) | Equality to an evaluator omits construction contract terms. |
| [799](../../../../corpus/civil_code_contracts.md#L1167) | [`court_ceiling_calendar_year`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean#L906) | An appraisal deadline leaves completion inspection open. |
| [801](../../../../corpus/civil_code_contracts.md#L1173) | [`advance_notice_never_positive`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionRepairCosts.lean#L618) | A repair notice result omits the claim for free repair or rework. |
| [806](../../../../corpus/civil_code_contracts.md#L1183) | [`outside_temporal_scope`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/RetentionReturnStart.lean#L536) | Temporal scope of retention omits construction contract termination. |
| [903](../../../../corpus/civil_code_contracts.md#L1477) | [`notice_iff`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CustodyClaims.lean#L342) | Litigation notice leaves a lien for unpaid fees open. |
| [922](../../../../corpus/civil_code_contracts.md#L1539) | [`andF_yes_iff`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionDisposal.lean#L79) | Evidence conjunction omits adherence to or changes in instructions. |
| [937](../../../../corpus/civil_code_contracts.md#L1579) | [`s2_effect_counterexamples`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyBinding.lean#L624) | Article 940 early termination examples omit the definition of a property service contract. |
| [960](../../../../corpus/civil_code_contracts.md#L1661) | [`candidates_not_current`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionDisposal.lean#L492) | Candidate status leaves application of mandate rules by analogy open. |
| [1260](../../../../corpus/civil_code_supplementary.md#L13) | [`amendment_reset_counterexamples`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyTemporal.lean#L491) | Transitional date examples omit commencement and repeal. |
