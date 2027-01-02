## Maritime Law Chapter IX: salvage — no cure no pay, the reward ceiling, and special compensation

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeSalvage`.

Chapter IX (Articles 180–201, 22 articles) lands `MaritimeSalvage.lean` (146 theorems), covering all 22 articles.

### Scope, definitions and exclusion (Articles 180–183)

Article 180(1)'s scope is `salvageScopeOk` (waters at sea or navigable waters connected therewith + salvage of a vessel or other property in danger); missing either element removes the chapter (`salvage_scope_outside_waters`, `salvage_scope_not_vessel_or_property`). Paragraph 2 brings in craft other than vessels that are not used for military or government service (`nonMilitaryCraftSalvageCovered`, `military_or_government_craft_excluded`). Paragraph 3 separates mandatory provisions (`mandatoryArticle`: Articles 185, 186, 187) from suppletive ones (`chapterRuleEffective`): the rest applies only where the contract has no or no different agreement, while mandatory rules survive a contrary agreement (`mandatory_rule_overrides_contract`, `default_rule_displaced_by_contract`, `default_rule_applies_without_different_agreement`); Article 196 is likewise suppletive (`article_196_default_only`).

Article 181 requires property to be neither permanently nor intentionally attached to the shore (`isSalvageProperty`), includes freight at risk (`freightAtRiskIncluded`), and lists three salvage payment forms (`salvagePaymentKinds`, length 3). Article 182 excludes fixed and floating platforms and mobile offshore drilling units already in place for exploration, exploitation or production of seabed mineral resources (`excludedInstallations`, length 3; `installationExcluded`). Article 183 imposes on the master a duty to save life at sea unless it seriously endangers the ship and those on board (`masterLifeSalvageDuty`).

### Salvage contract (Articles 184–185)

Agreement between salvor and salvee forms the contract (`salvageContractFormed`); the master of the vessel in danger may bind the shipowner (`masterBindsShipowner`), and the master or shipowner may bind the owners of property on board (`masterOrShipownerBindsCargoOwners`). Article 185's two grounds for annulment or variation (duress/distress plus manifest unfairness; payment clearly excessive or clearly too low for the services actually rendered) are disjoined in `salvageContractVoidable`; absent both the contract stands (`ordinary_salvage_contract_not_voidable`).

### Duties of salvor and salvee (Articles 186–187)

Article 186's four salvor duties (due care, preventing or minimising environmental damage, seeking other salvors when reasonably necessary, accepting reasonable requests) are enumerated in `salvorDuties` and conjoined in `salvorDutiesOk`; the proviso for unreasonable requests is `unreasonableRequestLeavesRewardIntact`. Article 187's three salvee duties (co-operation, preventing or minimising environmental damage, timely acceptance of reasonable delivery requests once the property is at a safe place) are enumerated in `salveeDuties` and conjoined in `salveeDutiesOk`.

### No cure no pay (Article 188)

`effectAchieved salvedValue := decide (0 < salvedValue)` takes **positive salved value** as the test of effect: both total and partial salvage count once salved value is positive (`partial_effect_is_effect`), and zero salved value means no effect (`no_effect_when_no_value`, `effect_achieved_iff_positive_value`). An effective salvage earns a reward (`rewardEntitlement`, `effective_salvage_entitled`); without effect there is no salvage payment except under Article 191 or another law (`salvagePaymentEntitlement`, `no_effect_without_exception_no_payment`, `no_effect_with_exception_still_entitled`).

### Ten factors and the reward ceiling (Article 189)

The ten factors of paragraph 1 are enumerated in `salvageFactors` (length 10) and treated as external discretionary inputs. Paragraph 2's rule that reward may not exceed the salved value of the ship and other property is modelled as `rewardCap reward salvedValue = min reward salvedValue`: `reward_cap_le_salved_value` proves the capped reward never exceeds salved value; rewards below the ceiling are unchanged (`reward_within_cap_unchanged`), those above are cut to salved value (`reward_above_cap_reduced_to_salved_value`), zero salved value yields zero ceiling (`zero_salved_value_zero_reward`), and the ceiling never raises a claim (`reward_cap_never_exceeds_claim`).

### Salved value (Article 190)

`salvedValue gross deductions = gross - deductions`, with deductions totalling taxes, inspection and quarantine fees, and unloading, storage, valuation and sale costs (`totalDeductions`); salved value never exceeds the estimated value or actual sale proceeds (`salved_value_le_gross`) and more deductions give a lower value (`more_deductions_less_salved_value`). Paragraph 2 excludes the crew's private effects and passengers' accompanied baggage (`includedInSalvedValue`).

### Special compensation (Article 191)

Three tiers are fixed by `specialCompPercent`: base 100% of salvage expenses, 130% where an effect of preventing or minimising environmental damage is achieved, and a court/arbitral ceiling of 200%; `specialCompensation expense tier = expense * specialCompPercent tier / 100`. Theorems: base equals the expenses (`base_special_comp_equals_expense`), the ceiling is twice the expenses (`court_maximum_is_twice_expense`), and base ≤ environmental-effect tier ≤ ceiling (`base_within_environment_effect`, `environment_effect_within_court_maximum`); for expenses 1000 the tiers give 1000, 1300 and 2000 (`special_comp_tier_example`).

Paragraph 4's difference rule is `specialCompPayment`: nothing payable when reward is not lower than special compensation (`special_comp_only_when_exceeds_reward`), otherwise the difference (`special_comp_payment_is_difference`), never exceeding special compensation itself (`special_comp_payment_le_special`). With effect, total payment equals the larger of reward and special compensation (`total_payment_equals_max_with_effect`) and is at least the reward (`effective_payment_at_least_reward`).

**Boundary with no cure no pay**: without effect and outside special compensation, only special compensation remains (`no_effect_payment_only_special`); where the salvage concerns a vessel or cargo posing an environmental damage threat, special compensation equal to the salvage expenses is still payable despite no effect (`environmental_salvage_no_effect_pays_expense`) — the statutory reversal of no cure no pay. Paragraph 5 allows total or partial deprivation for the salvor's fault (`specialCompAfterFault`: `salvor_fault_may_reduce_special_comp`, `salvor_fault_may_forfeit_all_special_comp`, `no_fault_special_comp_intact`); paragraph 6 preserves the shipowner's recourse against other salvees (`owner_keeps_recourse_right`).

### Apportionment and multiple salvors (Articles 192–193)

Article 192 apportions by salved value: `apportionByValue` reuses `proRataNumerator`, and `apportion_by_value_conserves` proves the numerators sum to reward times total salved value; `valueShare` expresses an individual integer share, with the example reward 100 over salved values 200 and 800 giving 20 and 80 summing to 100 (`value_share_200_of_1000`, `value_share_800_of_1000`, `value_shares_sum_to_reward`). Article 193 lets multiple salvors agree on the reward or, failing agreement, go to court or arbitration (`multiSalvorReward`, `agreed_multi_salvor_reward_controls`, `no_agreement_court_or_arbitration`).

### Life salvage, exclusion grounds and misconduct (Articles 194–196)

Article 194: a life salvor claims no remuneration from those saved (`lifeSalvageFromRescuedPersons = 0`) but takes a reasonable share of the salvage payment, capped by that payment (`lifeSalvageShare`, `life_salvage_share_capped_by_pool`, `life_salvage_share_positive`). Article 195: salvage in normal performance of towage or other service contracts earns no payment unless it is special service outside the obligation (`salvageEligibleByServiceBasis`); salvage against an express and reasonable refusal earns no payment (`salvageEligibleAgainstRefusal`).

Article 196 requires cancellation or reduction if the salvor's fault makes salvage necessary or more difficult, or the salvor commits fraud or other dishonesty. Article 180(3) makes this a default rule (`article_196_default_only`). `salvagePaymentAfterSalvorMisconduct` separates the ground from the external decision `SalvageMisconductDecision`. Without the ground, every decision returns `some amount` (`no_salvor_misconduct_payment_intact`). With the ground, `salvor_misconduct_decision_cases` covers these outcomes:

- Cancellation (`.cancel`) returns `some 0` (`salvor_misconduct_cancel_zero`).
- A reduction (`.reduce reduction`) requires `0 < reduction ≤ amount` and returns `some (amount - reduction)` (`salvor_misconduct_partial_reduction`). A positive reduction below the original amount leaves a positive balance (`salvor_misconduct_partial_reduction_leaves_balance`).
- Zero and excessive reductions both return `none` (`salvor_misconduct_zero_reduction_rejected`, `salvor_misconduct_excess_reduction_rejected`).

`salvor_misconduct_payment_strictly_decreases` proves that when the ground exists and the original amount is positive, every valid payment is strictly smaller. From 1000, a reduction of 300 leaves 700, cancellation leaves 0, and the absence of a ground preserves 1000 (`salvor_misconduct_1000_700_0_example`). With the ground, reductions of 0 and 1001 are invalid; a reduction of 1000 leaves 0 (`salvor_misconduct_reduction_boundaries`).

### Security, interim payment and auction (Articles 197–199)

Article 197: the salvee provides satisfactory security on the salvor's request (`securityOnRequest`); the shipowner uses best efforts to make cargo owners provide security before delivery (`ownerBestEffortsForCargoSecurity`); without satisfactory security and the salvor's consent the salved property may not be removed (`removalAllowed`: `removal_without_security_or_consent_prohibited`, `removal_with_security_allowed`, `removal_with_consent_allowed`). Article 198: security is reduced by any interim payment (`remainingSecurity`, `interim_payment_reduces_security`, `more_interim_payment_less_security`).

Article 199: after 90 days from salvage, where payment is not made and no satisfactory security is provided, the salvor may apply for a court-ordered forced sale (`auctionEligible`, `auction_not_before_ninety_days`, `auction_at_ninety_days`, `no_auction_after_payment_or_security`); early sale is available where the property cannot be kept, is hard to keep, or keeping costs may exceed its value (`earlyAuctionEligible`). Costs come first (`proceedsAfterCosts`); costs, salvage payment and refunded surplus conserve the proceeds (`auction_proceeds_conserved`); surplus is refunded (`surplus_refunded_to_salvee`), and any shortfall may be recovered (`auctionShortfall`, `salvor_recovers_shortfall`, `no_shortfall_when_proceeds_sufficient`). Proceeds unclaimed for one year from the sale go to the State (`unclaimedYearElapsed`, `escheatsToState`, `escheat_not_before_one_year`, `escheat_after_one_year_unclaimed`, `claimed_property_not_escheated`).

### Ships of the same owner and State authority operations (Articles 200–201)

Salvage between ships of the same owner is covered (`salvageEligibleByOwnership`, `same_owner_ships_salvage_covered`, `different_owner_ships_salvage_covered`); where a competent State authority operates or controls the salvage, the salvor enjoys the chapter's rights and compensation (`stateAuthorityOperationCovered`, `state_authority_salvage_covered`, `non_state_authority_operation_outside_article_201`).

### Interpretive gaps (all registered as `interpretiveGap`, not legislative defects)

1. **Article 191(2), base of the "increase shall not exceed 100% of expenses"**: whether the whole increase over the 100% base is capped at 100% (total ceiling 200%) or a further increase of up to 100% is added to the 30% environmental-effect increase (total 230%). `specialCompensation` adopts the 200% reading; `cap_readings_differ` proves the two readings differ in amount.
2. **Rounding in Article 192 apportionment**: reward 100 over three salved values of 1 gives 33 each, summing to 99 (`apportion_rounding_shortfall`); the statute fixes no rounding rule.
3. **Starting point of "90 days from salvage" in Article 199**: from the end of operations, from arrival, or from delivery is unspecified; `auction_start_date_readings_differ` proves the same calendar day yields different results under different starting points.
4. **Boundary of the "special service outside the obligation" proviso in Article 195(1)**: classification of the same service decides the entitlement (`special_service_classification_changes_eligibility`).
5. **"Reasonable share" in Article 194**: no formula; `lifeSalvageShare` records a share capped by the salvage payment, with the exact amount left to discretion.

### Key theorem index

| Section | Theorems |
|---|---|
| Scope, definitions and exclusion (Articles 180–183) | `salvage_scope_outside_waters`, `salvage_scope_not_vessel_or_property`, `military_or_government_craft_excluded`, `article_185_mandatory`, `article_186_mandatory`, `article_187_mandatory`, `default_rule_displaced_by_contract`, `default_rule_applies_without_different_agreement`, `mandatory_rule_overrides_contract` |
| Salvage contract (Articles 184–185) | `ordinary_salvage_contract_not_voidable` |
| No cure no pay (Article 188) | `partial_effect_is_effect`, `no_effect_when_no_value`, `effect_achieved_iff_positive_value`, `effective_salvage_entitled`, `no_effect_without_exception_no_payment`, `no_effect_with_exception_still_entitled` |
| Ten factors and the reward ceiling (Article 189) | `reward_cap_le_salved_value`, `reward_within_cap_unchanged`, `reward_above_cap_reduced_to_salved_value`, `zero_salved_value_zero_reward`, `reward_cap_never_exceeds_claim` |
| Salved value (Article 190) | `salved_value_le_gross`, `more_deductions_less_salved_value` |
| Special compensation (Article 191) | `base_special_comp_equals_expense`, `court_maximum_is_twice_expense`, `base_within_environment_effect`, `environment_effect_within_court_maximum`, `special_comp_tier_example`, `special_comp_only_when_exceeds_reward`, `special_comp_payment_is_difference`, `special_comp_payment_le_special`, `total_payment_equals_max_with_effect`, `effective_payment_at_least_reward`, `no_effect_payment_only_special`, `environmental_salvage_no_effect_pays_expense`, `salvor_fault_may_reduce_special_comp`, `salvor_fault_may_forfeit_all_special_comp`, `no_fault_special_comp_intact`, `owner_keeps_recourse_right` |
| Apportionment and multiple salvors (Articles 192–193) | `apportion_by_value_conserves`, `value_share_200_of_1000`, `value_share_800_of_1000`, `value_shares_sum_to_reward`, `agreed_multi_salvor_reward_controls`, `no_agreement_court_or_arbitration` |
| Life salvage, exclusion grounds and misconduct (Articles 194–196) | `life_salvage_share_capped_by_pool`, `life_salvage_share_positive`, `article_196_default_only`, `no_salvor_misconduct_payment_intact`, `salvor_misconduct_cancel_zero`, `salvor_misconduct_zero_reduction_rejected`, `salvor_misconduct_partial_reduction`, `salvor_misconduct_partial_reduction_leaves_balance`, `salvor_misconduct_excess_reduction_rejected`, `salvor_misconduct_decision_cases`, `salvor_misconduct_payment_strictly_decreases`, `salvor_misconduct_reduction_boundaries`, `salvor_misconduct_1000_700_0_example` |
| Security, interim payment and auction (Articles 197–199) | `removal_without_security_or_consent_prohibited`, `removal_with_security_allowed`, `removal_with_consent_allowed`, `interim_payment_reduces_security`, `more_interim_payment_less_security`, `auction_not_before_ninety_days`, `auction_at_ninety_days`, `no_auction_after_payment_or_security`, `auction_proceeds_conserved`, `surplus_refunded_to_salvee`, `salvor_recovers_shortfall`, `no_shortfall_when_proceeds_sufficient`, `escheat_not_before_one_year`, `escheat_after_one_year_unclaimed`, `claimed_property_not_escheated` |
| Ships of the same owner and State authority operations (Articles 200–201) | `same_owner_ships_salvage_covered`, `different_owner_ships_salvage_covered`, `state_authority_salvage_covered`, `non_state_authority_operation_outside_article_201` |
| Interpretive gaps (all registered as `interpretiveGap`, not legislative defects) | `cap_readings_differ`, `apportion_rounding_shortfall`, `auction_start_date_readings_differ`, `special_service_classification_changes_eligibility` |

### Legal source and model registration

| Module | Source ID | Edition | Registered articles | Theorems |
|---|---|---|---|---|
| `MaritimeSalvage.lean` | `maritime_law` | 2025-10-28 | Articles 180–201 | 146 |

The main source is Article 188 (no cure no pay); the other 21 articles are registered through `supporting`; `moduleJudgments` registers 56 substantive judgments and the value of `statuteModel` is that tuple, so source and judgments close over the same dependency closure.

### Out of scope

Platforms in place for seabed mineral operations and mobile offshore drilling units are excluded by Article 182; the negotiation, litigation and arbitration procedure and evidence rules are not expanded; the weights of the ten factors in Article 189, case-specific classification of special services under Article 195 and the assessment of salvage expenses under Article 191 are external facts and discretion; the one-year period in Article 199 is approximated as 365 days; substantive overlaps with general average and maritime liens are not expanded here.
