## Maritime Law Chapter 10 General Average: Elements, Three Sets of Amount Formulas and Contribution Conservation

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeGeneralAverage`.

Chapter 10 (Articles 202–212, 11 articles) is formalised in `MaritimeGeneralAverage.lean` (57 theorems), covering all 11 articles.

### Elements and exclusions (Article 202)

The elements are carried by six Boolean fields of `GeneralAverageAct`: same maritime voyage (`sameVoyage`), common danger (`commonDanger`), for common safety (`commonSafetyPurpose`), intentionally (`intentional`), reasonably (`reasonable`), and directly caused (`directLoss`). `qualifiesAsGeneralAverage` takes their conjunction. `general_average_requires_all_elements` proves that all six elements make a general average; `general_average_without_common_danger` and `general_average_without_direct_loss` prove that lacking common danger or direct loss defeats it.

`excludedFromGeneralAverage` takes the disjunction of three exclusions: loss caused by delay (including market loss and other indirect loss) and loss or expense caused by pollution. `delay_loss_excluded`, `indirect_loss_excluded` and `pollution_loss_excluded` prove each exclusion. `allowable` conjoins the elements with the exclusions: `allowable_all_elements` gives the allowable case, and `excluded_loss_not_allowable` proves that a delay loss is not allowable even if the other elements are present.

### Port-of-refuge expenses and substituted expenses (Articles 203, 204)

`portOfRefugeExpensesAllowable` conjoins vessel damage, safe completion of the voyage and necessary repairs; `port_of_refuge_expenses_allowable`, `port_of_refuge_requires_safe_completion` and `port_of_refuge_requires_repair` prove the positive case and the negative cases. `portOfRefugeItems` enumerates the four items (port charges, crew wages and provisions, fuel and stores, and loss or expense of unloading, storing, reloading or shifting), with `port_of_refuge_items_count`.

The Article 204 cap is `substitutedExpense additional original = min additional original`: `substituted_expense_le_original` proves that the substituted expense allowed into general average never exceeds the substituted general average special expense; `substituted_expense_le_additional` proves it also does not exceed the actual extra expense. Within the original amount it is allowed in full (`substituted_expense_within_original_keeps_additional`), above it is capped (`substituted_expense_exceeds_original_capped`). `substitutionAllowed` requires the original expense itself to be allowable (`substitution_requires_allowable_original`).

### Burden of proof and fault (Articles 205, 206)

`burdenOfProofOnClaimant` records that the party requesting contribution bears the burden of proving the loss is allowable (`claimant_bears_burden`); `allowableOnlyIfProven` records that an unproven loss is not allowed (`unproven_claim_not_allowable`). Under Article 206, `gaContributionRightPreserved` is always true: fault possibly causing the accident does not extinguish the claim for contribution (`contribution_right_survives_fault`); `faultDefencesAvailable` records that the non-faulty or the faulty party may claim compensation or raise a defence on that fault (`fault_defence_available`).

### Three formulas for general average sacrifice (Article 207)

- Ship: `shipSacrificeByRepair repairCost newForOldDeduction = repairCost - newForOldDeduction` (reasonable repair cost less reasonable new-for-old deduction; `ship_sacrifice_repair_le_cost`); `shipSacrificeUnrepaired reasonableDepreciation estimatedRepair = min reasonableDepreciation estimatedRepair` (unrepaired: reasonable depreciation, capped by estimated repair cost; `ship_sacrifice_unrepaired_le_estimated_repair`); `shipSacrificeTotalLoss soundValue nonGARepair damagedValue = soundValue - nonGARepair - damagedValue` (actual total loss or repair cost exceeding repaired value; `ship_sacrifice_total_loss_le_sound_value`).
- Cargo: `cargoSacrificeLost shippedValue insurance totalFreight savedFreight` returns `Option Nat`, with total freight `totalFreight` and freight saved by the sacrifice `savedFreight` as separate inputs: only where `savedFreight ≤ totalFreight` does it return `some (shippedValue + insurance + (totalFreight - savedFreight))`. `cargo_sacrifice_lost_formula` proves the formula over the whole valid domain; `cargo_sacrifice_lost_no_saved_freight` (nothing saved: shipped value plus insurance plus total freight) and `cargo_sacrifice_lost_all_freight_saved` (all freight saved: shipped value plus insurance) give the two boundary cases; `cargo_sacrifice_lost_amount_range` gives the range bounds and `cargo_sacrifice_lost_antitone` proves non-increase as the saved freight rises within the valid domain. `savedFreight > totalFreight` is out of domain (saved freight exceeds total freight) and returns `none` (`cargo_sacrifice_lost_rejects_excess`), never truncated by natural-number subtraction. Prepaid non-refundable freight belongs to total freight and is not saved by the sacrifice; it is not set off against total freight. Examples: with shipped value 1000, insurance 50 and total freight 100, saved freight 0, 40 and 100 gives 1150, 1110 and 1050 respectively (`cargo_sacrifice_lost_examples`); saved freight 101 or 1000 gives `none` (`cargo_sacrifice_lost_excess_examples`). `cargoSacrificeDamagedSold shippedValue insurance freight netProceeds = shippedValue + insurance + freight - netProceeds` (damaged cargo sold before agreement on the degree of damage; `cargo_sacrifice_damaged_sold_le_gross`).
- Freight: `freightSacrifice freightLost operatingExpensesSaved = freightLost - operatingExpensesSaved` (`freight_sacrifice_le_freight_lost`); it is zero when the operating expenses cover the lost freight (`freight_sacrifice_zero_when_expenses_cover`).

### Three formulas for contributory value and conservation of contribution (Article 208)

- Ship: `shipContributoryBySound soundValue nonGALoss = soundValue - nonGALoss` (sound value at voyage termination less loss not from general average), or `shipContributoryByActual actualValue gaSacrifice = actualValue + gaSacrifice` (actual value at voyage termination plus general average sacrifice); `ship_contributory_sound_le_sound`, `ship_contributory_actual_at_least_actual`.
- Cargo: `cargoContributoryByShipped shippedValue insurance freight nonGALoss freightAtCarrierRisk = shippedValue + insurance + freight - nonGALoss - freightAtCarrierRisk` (`cargo_contributory_shipped_le_gross`), or `cargoContributoryBySale netProceeds gaSacrifice = netProceeds + gaSacrifice` (cargo sold before arrival). `passengerLuggageContributory = false`, with `passenger_luggage_not_contributory`: passengers' luggage and personal effects do not contribute.
- Freight: `freightContributory freightAtRiskAtEnd operatingExpensesAfterGA gaSacrifice = freightAtRiskAtEnd - operatingExpensesAfterGA + gaSacrifice`.

**Ratio and conservation**: the contribution ratio is the party's contributory value divided by the total contributory value; the denominator is `totalContributoryValue contributories = totalWeight contributories` (the sum of all contributory values). `contributionNumerators` reuses `proRataNumerator`. `contribution_numerators_sum` proves that the sum of the numerators equals sacrifice total × total contributory value. `contributionAmount sacrificeTotal basis denominator = sacrificeTotal * basis / denominator`; `contribution_sum_eq_sacrifice_of_divides` proves that when the total contributory value divides the sacrifice total (`sacrificeTotal = totalWeight * k`, positive denominator), the contributions of all parties sum to the total general average sacrifice. There is no rounding dust when the division is exact.

### Undeclared, misdeclared and under-declared cargo (Article 209)

`undeclaredCargoParticipates = true`: undeclared or misdeclared cargo still contributes (`undeclared_cargo_participates`); `undeclaredCargoSacrificeAllowable = false`: its own special sacrifice is not allowed (`undeclared_cargo_sacrifice_excluded`). `underdeclaredContributoryValue` uses the actual value for contribution and `underdeclaredSacrificeBasis` uses the declared value for sacrifice; `underdeclared_actual_and_declared_basis` proves both.

### Interest, security and adjustment rules (Articles 210–212)

Article 210: `interestBearing isSpecialSacrifice isAdvance = isSpecialSacrifice || isAdvance`, with `special_sacrifice_bears_interest` and `advance_bears_interest`. Article 211: `securityRequired` records that interested parties may require contribution security (`security_required_on_request`); `depositCustodianIsAdjuster` records that a cash deposit is paid into a bank in the name of the average adjuster as custodian (`deposit_in_adjuster_name`); `finalLiabilityAfterSecurity finalShare deposit = finalShare`, and `security_does_not_change_final_liability` proves that providing, using or returning the deposit does not change final contribution liability. Article 212: `adjustmentRuleEffective` records that contract rules prevail (`contract_rule_prevails`), `chapterRuleApplies` records that the chapter applies absent agreement (`chapter_rule_without_contract`), and an agreed rule excludes the chapter (`contract_rule_excludes_chapter`).

### Interpretive gaps (all registered as `interpretiveGap`, not legislative defects)

1. **"Beneficiary" in Article 208 and contribution by unsaved cargo**: the text limits contributors to "beneficiaries", but the contributory-value formulas do not expressly remove cargo lost and unsaved. `nonSalvedCargoContributes` reads `true` as beneficiary-only contribution and `false` as participation under the contributory-value formula; `non_salved_cargo_readings_differ` proves the two readings give opposite answers for the same unsaved cargo.
2. **"Reasonable new-for-old deduction" in Article 207**: no formula is given; the amount is left to reasonable assessment.
3. **Interest under Article 210**: rate, start and end of the period are not specified.
4. **Characterisation and proof of undeclared, misdeclared or under-declared cargo under Article 209**: the text does not state how this interacts with the general burden of proof in Article 205.
5. **Scope of "other special circumstances" in Article 203**: the residual category is not defined.

### Key theorem index

| Section | Theorems |
|---|---|
| Elements and exclusions (Article 202) | `general_average_requires_all_elements`, `general_average_without_common_danger`, `general_average_without_direct_loss`, `delay_loss_excluded`, `indirect_loss_excluded`, `pollution_loss_excluded`, `allowable_all_elements`, `excluded_loss_not_allowable` |
| Port-of-refuge expenses and substituted expenses (Articles 203, 204) | `port_of_refuge_expenses_allowable`, `port_of_refuge_requires_safe_completion`, `port_of_refuge_requires_repair`, `port_of_refuge_items_count`, `substituted_expense_le_original`, `substituted_expense_le_additional`, `substituted_expense_within_original_keeps_additional`, `substituted_expense_exceeds_original_capped`, `substitution_requires_allowable_original` |
| Burden of proof and fault (Articles 205, 206) | `claimant_bears_burden`, `unproven_claim_not_allowable`, `contribution_right_survives_fault`, `fault_defence_available` |
| Three formulas for general average sacrifice (Article 207) | `ship_sacrifice_repair_le_cost`, `ship_sacrifice_unrepaired_le_estimated_repair`, `ship_sacrifice_total_loss_le_sound_value`, `cargo_sacrifice_lost_formula`, `cargo_sacrifice_lost_rejects_excess`, `cargo_sacrifice_lost_no_saved_freight`, `cargo_sacrifice_lost_all_freight_saved`, `cargo_sacrifice_lost_amount_range`, `cargo_sacrifice_lost_antitone`, `cargo_sacrifice_lost_examples`, `cargo_sacrifice_lost_excess_examples`, `cargo_sacrifice_damaged_sold_le_gross`, `freight_sacrifice_le_freight_lost`, `freight_sacrifice_zero_when_expenses_cover` |
| Three formulas for contributory value and conservation of contribution (Article 208) | `ship_contributory_sound_le_sound`, `ship_contributory_actual_at_least_actual`, `cargo_contributory_shipped_le_gross`, `passenger_luggage_not_contributory`, `contribution_numerators_sum`, `contribution_sum_eq_sacrifice_of_divides` |
| Undeclared, misdeclared and under-declared cargo (Article 209) | `undeclared_cargo_participates`, `undeclared_cargo_sacrifice_excluded`, `underdeclared_actual_and_declared_basis` |
| Interest, security and adjustment rules (Articles 210–212) | `special_sacrifice_bears_interest`, `advance_bears_interest`, `security_required_on_request`, `deposit_in_adjuster_name`, `security_does_not_change_final_liability`, `contract_rule_prevails`, `chapter_rule_without_contract`, `contract_rule_excludes_chapter` |
| Interpretive gaps (all registered as `interpretiveGap`, not legislative defects) | `non_salved_cargo_readings_differ` |

### Legal source and model registration

| Module | Source ID | Edition | Registered articles | Theorems |
|---|---|---|---|---|
| `MaritimeGeneralAverage.lean` | `maritime_law` | 2025-10-28 | Articles 202–212 | 57 |

The main source is Article 202 (definition and exclusions), the other ten articles are registered through `supporting`; `moduleJudgments` registers 39 substantive judgments, and the value of `statuteModel` is that tuple, so source and judgments close over the same dependency closure. Conservation reuses `MaritimeCore.proRataNumerator` and `numerator_conserve`.

### Out of scope

The detailed adjustment procedure, the accounting treatment of general average security, and the interaction with hull insurance are not expanded. New-for-old deductions, reasonable depreciation, estimated repair costs and other valuations, the interest rate and period under Article 210, "other special circumstances" under Article 203, and the characterisation and proof under Article 209 are external facts or interpretive gaps. The relation between "beneficiary" in Article 208 and unsaved cargo is recorded as two readings. The statute does not specify a rounding rule for non-exact contribution ratios; the module proves the numerator identity and the contribution conservation in the divisible case only.
