## Maritime Law Chapter 13 (first half): Insurable Value Formulas, the Insured-Amount Cap, Layered Consequences of Non-Disclosure and the Warranty Time Split

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract`.

The first half of Chapter 13 (Articles 240–262, 23 articles) is formalised in `MaritimeInsuranceContract.lean` (67 theorems), covering all 23 articles. It covers Section 1 general provisions (Articles 240–245), Section 2 formation, rescission and transfer of the contract (Articles 246–259), and Section 3 the insured's obligations (Articles 260–262). Section 4 of Chapter 13 (the insurer's liability), starting at Article 263, is outside this module.

### Contract definition, contents and insurable subjects (Articles 240–242)

The closed enumerations of Articles 241 and 242 are carried by inductive types. The eight contract-content items are enumerated by `ContractContentItem`; `contractContentList` has exactly eight entries (`contract_content_list_has_eight`, `every_contract_content_listed`). The seven insurable subjects of Article 242 are enumerated by `InsurableSubject` (ship, cargo, ship operating income, expected cargo profit, crew wages and other remuneration, liability to third parties, and other property, liabilities and expenses); `insurable_subject_list_has_seven` and `every_insurable_subject_listed` prove the list has seven entries and is exhaustive.

The maritime insurance accident in Article 240(2) is carried by `isMaritimeInsuranceAccident` (an agreed accident that is a maritime accident or an inland/land accident connected with maritime navigation). `maritime_insurance_accident_scope` establishes that an inland or land accident connected with maritime navigation qualifies and that an unagreed accident does not. As to reinsurance under Article 242(2), `original_insured_no_reinsurance_benefit_by_default` proves that, absent a contrary agreement, the original insured does not enjoy reinsurance benefits.

### Insurable value: agreed value prevails, and the four statutory formulas (Article 243)

`compensationValueBasis (agreedValue : Option Nat) (statutoryValue : Nat)` records Article 243(1): a written agreed value controls, and absent agreement the statutory formula applies. `compensation_value_basis_agreed_or_statutory` proves both branches. When no value is agreed, the four statutory formulas are:

- `shipInsurableValue`: hull, machinery and equipment, plus fuel, stores, tackle, provisions and fresh water on board, plus the insurance premium (a sum of nine components);
- `cargoInsurableValue`: invoice price at the place of dispatch (or the actual value of non-trade goods there), plus freight and the insurance premium;
- `freightInsurableValue`: total freight receivable by the carrier plus the insurance premium;
- `otherInsurableValue`: actual value of the subject matter plus the insurance premium.

`ship_and_cargo_values_formula` and `freight_and_other_values_formula` expand the four formulas item by item; all four formulas include the insurance premium `insurancePremium`.

### The insured-amount cap and the void excess (Article 244)

Article 244 provides that the insured amount may not exceed the insurable value and that the excess is void. `effectiveInsuredAmount = min insuredAmount insurableValue`: `effective_amount_equals_insured_when_within` proves that within the value the effective amount is the insured amount, while `effective_amount_equals_value_when_excess` proves it is cut down to the insurable value above it. `voidExcess = insuredAmount − effectiveInsuredAmount`: `excess_part_void` proves the excess equals the insured amount minus the insurable value and is positive; `excess_zero_when_within` proves there is no void excess when the amount is within value.

### The duty of disclosure and its layered consequences (Articles 247–248)

`disclosureDuty` conjoins four requirements: before conclusion, known or ought to be known by the insured, material, and not already known to the insurer without inquiry. `disclosure_duty_scope` gives the equivalence, and `insurer_known_unasked_or_after_conclusion_no_duty` proves that no disclosure is required where the insurer knew and did not ask and that the duty does not extend beyond the conclusion of the contract.

`DisclosureFault` distinguishes intentional from non-intentional non-disclosure:

- **Intentional non-disclosure**: `insurerMayDemandAdditionalPremium .intentional = false`, `premiumRefundableOnRescission .intentional … = false`, and `insurerLiableBeforeRescission .intentional … = false`, conjoined in `intentional_nondisclosure_consequences` — no demand for an additional premium, no refund of premium, and no liability for losses before rescission.
- **Non-intentional non-disclosure**: the insurer may rescind or require a corresponding increase in premium (`negligent_nondisclosure_additional_premium`); the refund rules are fixed by `premium_refund_rules_after_rescission` — full refund if rescinded before the insurance liability starts, unexpired premium refunded if rescinded after it starts, but for voyage insurance the insurer may retain the premium; `negligent_nondisclosure_liability` proves liability for losses before rescission, except where the undisclosed matter affected the occurrence of the accident.
- The right of rescission lapses if not exercised within 30 days from when the insurer knew or ought to have known the ground: `rescission_right_extinguished_after_thirty_days` proves it survives on day 30 and is extinguished on day 31.

### Standard-term prompt and explanation duties (Article 249)

Both duties in paragraph 1 use the scope defined by `clausePromptDutyTriggered`. A term exempting the insurer from liability or reducing its liability is itself material. Other terms materially affecting the insured also qualify. For `(exemption or reduction, material interest)`, the insurer must draw attention to `(true,false)`, `(true,true)` and `(false,true)`; only `(false,false)` falls outside the scope (`standard_clause_prompt_duty_trigger`, `standard_clause_prompt_duty_iff`). The duty to explain is assessed separately: `clauseExplanationDutyTriggered` also requires a request from the insured. Drawing attention to a term does not discharge this duty. A request alone cannot bring an ordinary term within it (`standard_clause_explanation_duty_cases`, `standard_clause_explanation_duty_iff`).

Paragraph 2 models only the insured's standing to contest inclusion of a term. `clauseDisclosureBreached` combines failure to draw attention to the term (`clausePromptDutyBreached`) and failure to give a clear explanation on request (`clauseExplanationDutyBreached`). `insuredMayAssertClauseNotPart` requires at least one such breach for a covered term, a resulting failure to notice or understand it (`failedToNoticeOrUnderstand`), and no actual or constructive knowledge of its content (`insured_may_assert_clause_not_part_iff`).

Once the insurer has drawn attention to a covered term, standing requires a request, no clear explanation, the causal consequence and no knowledge exception (`prompted_clause_claim_iff`). `requested_explanation_not_given_supports_claim` covers both `(true,false)` and `(true,true)`. Failure to draw attention to a material non-exemption term can also support a claim (`non_exemption_major_clause_breach_supports_claim`). An ordinary term, compliance or the knowledge exception defeats standing (`ordinary_clause_without_major_interest_no_claim`, `compliant_disclosure_no_claim`, `knowing_insured_cannot_assert_clause_not_part`, `knowing_insured_exception`).

### Subject already lost or impossible to lose at conclusion (Article 250)

`insurerLiableWhenSubjectAlreadyLost` is the negation of "the insured knew or ought to have known and the subject was already lost"; `insurerMayKeepPremiumOnKnownLoss` records the insurer's right to retain the premium; `insurerKnewSubjectImpossibleToLose` records the insurer's knowledge or constructive knowledge that the subject could not suffer loss, in which case the insured may recover the premium paid. `known_loss_at_conclusion_and_impossible_loss` conjuncts all three.

### Double insurance (Article 251)

The elements and pro-rata allocation use the same `Cover`, `isDoubleInsurance`, `statutoryShares`, `statutoryDenominator` and `shares_conserve_payable` criteria as Insurance Law Article 56; this criteria layer is inlined in the maritime module (main's Insurance Law module now uses the `Portfolio`/`Qualifies` API), so no other law module is required. The maritime-specific rule in Article 251(3) is carried by `highestInsurableValue`:

- Article 251(3) takes the highest insurable value among the contracts: `highest_insurable_value_dominates` proves every contract's insurable value is at most that highest value; `maritimeDoubleCompensationValue` and `maritime_double_uses_highest_contract_value` (300, 500, 400 → 500) fix the standard.
- `maritimeDoubleInsurance covers values = isDoubleInsurance covers (highestInsurableValue values)`: `maritime_double_requires_sum_exceeds_highest_value` proves the sum of insured amounts must still exceed the highest insurable value.
- Article 251(1) caps aggregate compensation at the damaged value: `maritime_double_aggregate_capped`; Article 251(2) allocates pro rata by insured amount: `maritime_double_shares_conserve`; the paying insurer's recourse: `excessPaidOverShare` and `excess_paid_insurer_recovers_from_others`.

### Rescission, transfer and open cover (Articles 252–259)

- Article 252: before the insurance liability starts the insured may rescind, paying a handling fee and receiving a premium refund (`insured_may_rescind_before_coverage`).
- Article 253: after the liability starts no rescission without a statutory or contractual ground (`after_coverage_rescission_rules`); the article's premium split is carried by `premiumForPeriod`, and `rescission_premium_conserves` proves premium from start to rescission plus premium from rescission to expiry equals the full-term premium.
- Article 254: after liability starts the insured may not rescind cargo carriage or voyage insurance (`cargo_voyage_insurance_no_rescission_after_start`).
- Article 255: effect of transfer of a cargo insurance policy and the joint liability of insured and transferee for unpaid premium (`cargo_insurance_transfer_effects`).
- Article 256: transfer of the ship insurance contract requires the insurer's consent; without it the contract rescinds upon transfer, or at voyage end if the transfer occurs mid-voyage (`ship_insurance_transfer_consent_and_timing`); unexpired premium is refunded after rescission (`ship_transfer_rescission_premium_refund`).
- Article 257: an open cover contract must be in writing (`open_cover_written_form_required`).
- Article 258: separate policies are issued on the insured's request, and where inconsistent with the open cover, the separate policy controls (`separate_policy_controls_on_inconsistency`).
- Article 259: intentional non-declaration or misdeclaration excludes liability for that shipment while the insurer may still collect the premium (`open_cover_intentional_nondisclosure`); for non-intentional non-declaration or misdeclaration the insured may supplement or correct, and the insurer is entitled to compute compensation by the Article 243(2) insurable value (`open_cover_negligent_correction_and_default_rule`); the article applies absent agreement or a different agreement.

### Premium payment and warranties (Articles 260–261)

Article 260: `immediatePremiumPayment` records the principle of immediate payment after conclusion, and `mayRefusePolicyBeforePremium` records the insurer's right to refuse to issue the policy before payment (`premium_payment_and_policy_issuance_rules`).

Article 261 splits time into three stages with `WarrantyStage` and carries liability in `insurerLiableForWarrantyBreach`:

1. **Before the breach of warranty**, the insurer is liable for losses.
2. **From the breach until the notice of rescission reaches the insured**, the insurer bears no liability, except where the insured proves either that the breach had no influence on the occurrence of the accident or that the accident occurred after the breach was cured.
3. **After the notice of rescission reaches the insured**, the contract has been rescinded and no liability remains.

`warranty_breach_time_split` conjoins the five cases. Rescission requires written notice and takes effect when the notice reaches the insured (`warranty_rescission_requires_written_notice_delivery`); on breach the insurer may rescind or require modified terms or an increased premium (`warranty_breach_remedies`).

### Notice and mitigation (Article 262)

`immediateNoticeAndMitigationDuty` and `followInsurerSpecialNotice` record the duties to notify immediately, take reasonable measures, and follow the insurer's special notice (`accident_notice_and_mitigation_duties`); `insurerLiableForExpandedLoss` and `expanded_loss_not_covered` prove that losses aggravated by a breach of the preceding paragraph are not covered.

### Modelling boundaries and interpretive gaps

1. Amounts, values, premiums and damaged values are recorded as `Nat` integers in fen, with no rounding; `premiumForPeriod` carries the Article 253(2) premium split as daily rate times days.
2. The written agreement in Article 243(1) is represented only by whether an `Option Nat` is present; the formal effect of writing is not expanded.
3. **Interpretive gap**: Article 261 expressly addresses only the stages before breach and from breach until the rescission notice arrives; it does not separately state liability after the notice arrives. The module records `afterRescissionNotice` as no liability, following the effect of rescission; this bridging position is registered as an interpretive gap.
4. Under Article 248 for non-intentional non-disclosure with liability started and a voyage policy, the text says the insurer "may not refund" the premium; the module records `premiumRefundableOnRescission … = false` as an authorised option, not a mandatory retention.
5. Whether the insured or insurer knew or ought to have known, whether the matter affected the accident, whether liability had started, whether the policy is a voyage policy, whether the contract provides otherwise, whether consent to transfer was given, and whether the breach was cured are external facts recorded only as Bool inputs or parameters.
6. Article 259(3) cross-refers to the insurable value in Article 243(2); the module records that cross-reference only through `openCoverUsesStatutoryValueOnNegligentMisdeclaration`, with the values themselves carried by the four Article 243 formulas.

### Key theorem index

| Section | Theorems |
|---|---|
| Contract definition, contents and insurable subjects (Articles 240–242) | `contract_content_list_has_eight`, `every_contract_content_listed`, `insurable_subject_list_has_seven`, `every_insurable_subject_listed`, `maritime_insurance_accident_scope`, `original_insured_no_reinsurance_benefit_by_default` |
| Insurable value: agreed value prevails, and the four statutory formulas (Article 243) | `compensation_value_basis_agreed_or_statutory`, `ship_and_cargo_values_formula`, `freight_and_other_values_formula` |
| The insured-amount cap and the void excess (Article 244) | `effective_amount_equals_insured_when_within`, `effective_amount_equals_value_when_excess`, `excess_part_void`, `excess_zero_when_within` |
| The duty of disclosure and its layered consequences (Articles 247–248) | `disclosure_duty_scope`, `insurer_known_unasked_or_after_conclusion_no_duty`, `intentional_nondisclosure_consequences`, `negligent_nondisclosure_additional_premium`, `premium_refund_rules_after_rescission`, `negligent_nondisclosure_liability`, `rescission_right_extinguished_after_thirty_days` |
| Standard-term prompt and explanation duties (Article 249) | `standard_clause_prompt_duty_trigger`, `standard_clause_prompt_duty_iff`, `standard_clause_explanation_duty_cases`, `standard_clause_explanation_duty_iff`, `non_exemption_major_clause_breach_supports_claim`, `ordinary_clause_without_major_interest_no_claim`, `requested_explanation_not_given_supports_claim`, `prompted_clause_claim_iff`, `knowing_insured_cannot_assert_clause_not_part`, `knowing_insured_exception`, `compliant_disclosure_no_claim`, `insured_may_assert_clause_not_part_iff` |
| Subject already lost or impossible to lose at conclusion (Article 250) | `known_loss_at_conclusion_and_impossible_loss` |
| Double insurance (Article 251) | `shares_conserve_payable`, `highest_insurable_value_dominates`, `maritime_double_uses_highest_contract_value`, `maritime_double_requires_sum_exceeds_highest_value`, `maritime_double_aggregate_capped`, `maritime_double_shares_conserve`, `excess_paid_insurer_recovers_from_others` |
| Rescission, transfer and open cover (Articles 252–259) | `insured_may_rescind_before_coverage`, `after_coverage_rescission_rules`, `rescission_premium_conserves`, `cargo_voyage_insurance_no_rescission_after_start`, `cargo_insurance_transfer_effects`, `ship_insurance_transfer_consent_and_timing`, `ship_transfer_rescission_premium_refund`, `open_cover_written_form_required`, `separate_policy_controls_on_inconsistency`, `open_cover_intentional_nondisclosure`, `open_cover_negligent_correction_and_default_rule` |
| Premium payment and warranties (Articles 260–261) | `premium_payment_and_policy_issuance_rules`, `warranty_breach_time_split`, `warranty_rescission_requires_written_notice_delivery`, `warranty_breach_remedies` |
| Notice and mitigation (Article 262) | `accident_notice_and_mitigation_duties`, `expanded_loss_not_covered` |

### Statute and model registration

| Module | Statute ID | Edition | Articles registered | Theorems |
|---|---|---|---|---|
| `MaritimeInsuranceContract.lean` | `maritime_law` | 2025-10-28 | Articles 240–262 | 67 |

The primary source is Article 243 (agreed insurable value and the four statutory formulas); the other 22 articles are registered in `statuteModel.supporting` as `relatedProvision`. `moduleJudgments` registers 61 substantive judgments, and the model value is that tuple, so source and judgments close over the same dependency closure. Seven further `@[legal_model]` definitions (`totalSumInsured`, `sameSubjectMatter`, `sameInsurableInterest`, `sameInsuredEvent`, `multipleInsurers`, `exceedsInsuredValue`, `isDoubleInsurance`) form the inlined double-insurance criteria layer for Article 251 and are not listed separately in `moduleJudgments`. All 23 quotation blocks (`statuteText` and the per-article texts) are taken verbatim from `corpus/maritime_law.md`.
