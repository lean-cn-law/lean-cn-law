## Maritime Law, Chapter 13 (second half): indemnity and payment — the three-way loss division, abandonment, subrogation and the indemnity cap

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceIndemnity`.

The second half of Chapter 13 (Articles 263–282, 20 articles) is modelled in `MaritimeInsuranceIndemnity.lean` (49 theorems), covering Section 4 on the insurer's liability (Articles 263–270), Section 5 on loss of the subject-matter insured and abandonment (Articles 271–276), and Section 6 on payment of indemnity (Articles 277–282). The indemnity cap and proportional structure connect to `effectiveInsuredAmount = min sumInsured insurableValue` in the preceding `MaritimeInsuranceContract.lean` (Article 244).

### Prompt payment, indemnity cap and under-insurance (Articles 263, 264)

Article 263's duty of prompt payment is recorded by `insurerPromptPaymentDuty`. The Article 264 cap is carried by `lossIndemnity`: total loss is paid by `totalLossPayable` (that is, `effectiveInsuredAmount`), and partial loss by `partialLossPayable` — where the sum insured does not exceed the insurable value, the payment is `loss × sumInsured ÷ insurableValue`, capped at the sum insured; where the sum insured exceeds the insurable value, it is truncated to the effective insured amount. `loss_indemnity_le_sum_insured` proves that indemnity never exceeds the sum insured for either total or partial loss; `proportional_partial_payable_le_loss` proves the proportional partial payment does not exceed the loss; `full_insurance_partial_loss_recovery` proves that under full insurance, with loss not exceeding the sum insured, the actual loss is paid.

### Accumulation across several accidents (Article 265)

`perAccidentPayable` limits each accident to the effective insured amount; `aggregateAccidentPayable` adds the per-accident payments without a policy-period aggregate cap, and `aggregate_can_exceed_sum_insured` proves the rule with two losses of 80 under a sum insured of 100, aggregating to 160. The proviso is carried by `successiveAccidentPayable`: when `priorPartialUnrepaired` and `newIsTotalLoss` both hold, only the effective insured amount is paid (as for a total loss), without adding the earlier partial loss; `unrepaired_partial_then_total_loss_pays_total` states the universal result.

### Sue-and-labour expenses, general average contribution and exclusions (Articles 266–270)

- Article 266: `sueAndLabourPayable` pays, in addition to the loss indemnity, the necessary and reasonable expenses of avoiding or reducing a recoverable loss, inspection and valuation, and compliance with the insurer's special notice. The expense payment itself is capped at the effective insured amount (`sue_and_labour_le_cap`) and, under under-insurance, proportioned to sum insured over insurable value. `sue_and_labour_paid_in_addition` proves that under full insurance with expenses within the sum insured the total is "loss indemnity + expenses", and `sue_and_labour_expense_can_exceed_indemnity` proves, with a total loss of 100 plus expenses of 50 giving 150, that expenses do not consume the loss indemnity.
- Article 267: `generalAveragePayable` pays the general average contribution in proportion to sum insured over contribution value where the sum insured is lower, and in full otherwise (`general_average_full_insurance_pays_full`, `general_average_under_insurance_proportional`).
- Article 268: `insurerLiableForIntentionalLoss` records that loss intentionally caused by the insured is not payable (`intentional_loss_not_paid`).
- Article 269: `cargoExcludedByStatute` covers the six statutory grounds (delay in navigation, delay in delivery, market fluctuations, natural wastage, inherent defect and natural characteristics, unsuitable packing), and `insurerLiableForCargoLoss` gives effect to "unless the contract otherwise provides"; `cargo_statutory_exclusions` and `cargo_agreement_overrides_exclusions` prove the exclusion and the priority of agreement respectively.
- Article 270: `shipExcludedByStatute` covers unseaworthiness at the commencement of the voyage and natural wear or corrosion; `unseaworthiness_exclusion_and_time_policy_exception` proves that under a time policy unseaworthiness unknown and not ought to have been known to the insured falls outside the exclusion; `insurerLiableForFreightLoss` applies the same rule to freight insurance (`freight_insurance_applies_ship_exclusion_rule`).

### The three-way loss division and actual total loss (Articles 271, 273, 274)

The three cases of actual total loss are carried by `isActualTotalLoss`: loss of the subject-matter, serious damage causing it to lose completely its original form or utility, and inability to restore it to the insured (`actual_total_loss_three_causes`). `isPartialLoss` means loss that is neither actual nor constructive total loss (`partial_loss_iff_not_total`); `classifyLoss` gives a single classification with actual total loss taking priority, and `loss_kind_exhaustive` proves the three categories are exhaustive. `missingVesselDeemedActualTotalLoss` carries Article 274: where the vessel has not arrived within a reasonable time and no news is received for 60 days, absent contrary agreement, she is deemed an actual total loss (`missing_sixty_days_deemed_actual_total_loss`); before 60 days she is not (`missing_before_sixty_not_deemed`), and contrary agreement excludes the rule (`missing_contract_override`).

### The critical test for constructive total loss (Article 272)

`shipConstructiveTotalLoss inevitable avoidCost insurableValue` means "actual total loss appears unavoidable, or the cost of avoiding it exceeds the insurable value"; the cargo version, `cargoConstructiveTotalLoss`, compares the sum of that cost and the cost of forwarding the goods to destination with the insurable value. `ship_constructive_total_loss_boundary_strict` and `cargo_constructive_total_loss_boundary_strict` prove that cost exactly equal to the insurable value, where actual total loss is not inevitable, is not a constructive total loss, while one fen more is — the text says "exceeds", so the boundary stands on the side of no constructive total loss. `constructive_total_loss_when_inevitable` proves that where actual total loss is inevitable, the amount of cost is immaterial.

### Abandonment (Articles 275, 276)

`abandonmentDutyTriggered` records that where the loss is a constructive total loss and the insured claims indemnity as for a total loss, the insured must abandon the subject-matter; `abandonmentClaimValid` requires a reasonable time and no conditions. `abandonmentResponse` carries `accepted / declined / deemedDeclined`, including the rule that the insurer's failure to give notice within a reasonable time is deemed a refusal; `abandonmentWithdrawable` proves that acceptance cannot be withdrawn. `abandonmentEffect` proves that upon acceptance all rights and obligations of the insured in the abandoned property pass to the insurer (`accepted_abandonment_transfers_all_rights_and_duties`).

### Subrogation, deductions and discharge (Articles 277–280)

`insurerMayRequireClaimProof` records the right to require proof before payment. `subrogationTriggered` is triggered by third-party causation and payment by the insurer; `subrogatedClaimAmount = min claimAgainstThirdParty indemnityPaid`, and `subrogated_claim_limited_to_indemnity_paid` proves the subrogated claim is limited to the indemnity paid. `abandonmentTransferObject` and `subrogationTransferObject` record the object transferred as `subjectMatterRightsAndDuties` (rights and obligations in the abandoned property) and `thirdPartyClaimRight` (the claim against the third party) respectively; `abandonment_and_subrogation_transfer_different_objects` proves they differ. Article 279's commensurate reduction is carried by `insurerMayReduceForWaiverOrFault` and `reducedIndemnity`, with `reduced_indemnity_le` proving the reduced amount does not exceed the original indemnity. Article 280's set-off and refund are carried by `payableAfterThirdPartyRecovery` and `refundFromInsurer`; `third_party_offset_prevents_double_recovery` proves double recovery is avoided, and `excess_recovery_refunded` proves the excess is refunded.

### The insurer's abandonment of rights and acquisition after total loss (Articles 281, 282)

Article 281 is carried by `insurerMayAbandonSubjectRightsToDischarge` (waiver of rights plus full payment of the agreed indemnity), `abandonmentNoticeWithinSevenDays` (notice within seven days; `seven_day_notice_boundary` proves the day-7/day-8 boundary), and `preNoticeMitigationCostsRepayable` (reimbursement of reasonable expenses paid before notice). Article 282 is carried by `insurerAcquiresAllSubjectRights`, `insurerAcquiresPartialSubjectRights` and `insurerSubjectRightShare`: for a total loss with the full sum insured paid and outside Article 281, the insurer acquires all rights under full insurance (`full_insurance_total_loss_acquires_all_rights`) and a proportional part of the rights under under-insurance (`under_insurance_acquires_partial_rights`), with a share below 100% (`under_insurance_right_share_less_than_full`).

### Modelling boundaries and interpretive gaps

1. Amounts, insurable values, expenses and indemnities are recorded as `Nat` integers in fen; proportional payments use `Nat` division without rounding. Repair costs, inspection costs and deduction amounts are input parameters.
2. **Interpretive gap (Article 272: who decides and when)**: the text does not say who determines that "actual total loss appears unavoidable", or at what point; the module carries this as the external `Bool` input `inevitable` without modelling the determination procedure.
3. **Interpretive gap (Article 275: reasonable time)**: "a reasonable time" has no fixed length; the module carries it as the `Bool` inputs `notifiedInTime` and `reasonableTime`, leaving it to external fact-finding.
4. **Interpretive gap (Article 266: order of the two caps)**: where the sum insured is below the insurable value, the text does not specify how "payment in proportion" interacts with "capped at an amount equal to the sum insured"; the module proportions first and then caps at the effective insured amount, registered as a modelling choice.
5. **Interpretive gap (concurrence of actual and constructive total loss)**: Article 273 defines partial loss as loss that is neither actual nor constructive total loss, but does not say whether constructive total loss may still be found once actual total loss has occurred; `classifyLoss` gives actual total loss priority and this is registered as an interpretive gap.
6. **Interpretive gap (amounts of "commensurate reduction" under Articles 279, 280)**: the text allows reduction and set-off without fixing how the amount is determined; the module takes the deduction amount and the amount already recovered from the third party as input parameters.
7. **Modelling choice (Article 265)**: each accident's payment is capped at the effective insured amount without repeating Article 264's under-insurance proportion; whether the later loss is a "total loss" for the proviso is carried as a `Bool` input.
8. Facts such as intention, seaworthiness, knowledge or ought-to-know, whether the contract otherwise provides, and whether expenses are necessary and reasonable are external facts carried only as `Bool` inputs.

### Key theorem index

| Section | Theorems |
|---|---|
| Prompt payment, indemnity cap and under-insurance (Articles 263, 264) | `loss_indemnity_le_sum_insured`, `proportional_partial_payable_le_loss`, `full_insurance_partial_loss_recovery` |
| Accumulation across several accidents (Article 265) | `aggregate_can_exceed_sum_insured`, `unrepaired_partial_then_total_loss_pays_total` |
| Sue-and-labour expenses, general average contribution and exclusions (Articles 266–270) | `sue_and_labour_le_cap`, `sue_and_labour_paid_in_addition`, `sue_and_labour_expense_can_exceed_indemnity`, `general_average_full_insurance_pays_full`, `general_average_under_insurance_proportional`, `intentional_loss_not_paid`, `cargo_statutory_exclusions`, `cargo_agreement_overrides_exclusions`, `unseaworthiness_exclusion_and_time_policy_exception`, `freight_insurance_applies_ship_exclusion_rule` |
| The three-way loss division and actual total loss (Articles 271, 273, 274) | `actual_total_loss_three_causes`, `partial_loss_iff_not_total`, `loss_kind_exhaustive`, `missing_sixty_days_deemed_actual_total_loss`, `missing_before_sixty_not_deemed`, `missing_contract_override` |
| The critical test for constructive total loss (Article 272) | `ship_constructive_total_loss_boundary_strict`, `cargo_constructive_total_loss_boundary_strict`, `constructive_total_loss_when_inevitable` |
| Abandonment (Articles 275, 276) | `accepted_abandonment_transfers_all_rights_and_duties` |
| Subrogation, deductions and discharge (Articles 277–280) | `subrogated_claim_limited_to_indemnity_paid`, `abandonment_and_subrogation_transfer_different_objects`, `reduced_indemnity_le`, `third_party_offset_prevents_double_recovery`, `excess_recovery_refunded` |
| The insurer's abandonment of rights and acquisition after total loss (Articles 281, 282) | `seven_day_notice_boundary`, `full_insurance_total_loss_acquires_all_rights`, `under_insurance_acquires_partial_rights`, `under_insurance_right_share_less_than_full` |

### Statute and model registration

| Module | Statute ID | Edition | Articles registered | Theorems |
|---|---|---|---|---|
| `MaritimeInsuranceIndemnity.lean` | `maritime_law` | 2025-10-28 | Articles 263–282 | 49 |

The primary source is Article 272 (the critical test for constructive total loss); the other 19 articles are registered in `statuteModel.supporting` as `relatedProvision`. `moduleJudgments` registers 46 substantive judgments (all 46 `@[legal_model]` definitions are in the tuple), and the model value is that tuple, so source and judgments close over the same dependency closure. All 20 quotation blocks (`statuteText` and the per-article texts) are taken verbatim from `corpus/maritime_law.md`.
