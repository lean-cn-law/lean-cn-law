## Ship charter contracts under the Maritime Law: time charter, bareboat charter and statutory off-hire

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipCharter`.

Chapter VI has 37 articles (127–163) in four sections. This batch lands `MaritimeShipCharter.lean` (122 theorems) covering Articles 127–128 and 138–163, 28 articles in all. The voyage-charter section (129–137) is not rebuilt: its substantive rules are supplied by Article 129(2), which refers to Chapter IV and is already modeled in `MaritimeCargoCarriage` and `MaritimeCargoDocuments`.

### General provisions: writing, and "this chapter is suppletive"

Article 127(2) requires charter contracts in writing; `all_three_kinds_need_writing` proves the requirement covers all three kinds with no exception, and `oral_charter_fails_form` shows an oral charter misses the formal requirement.

Article 128 is the structural clause of the chapter: its rules on the rights and duties of owner and charterer apply "only where the charter contract has no agreement or no different agreement". `chapterRuleEffective` separates the statutory conclusion from "a different agreement exists" and yields both directions: `chapter_rules_are_default_only` (a different agreement displaces the statutory rule) and `default_rule_applies_without_agreement` (absent one, the statutory rule applies unchanged). Suppletive does not mean hollow: both hold together.

The contrast is mandatory law. The chapter's only void clause is Article 129(3) (a voyage-charter term violating Articles 48 and 50 is void); `chapter_six_has_one_void_clause` and `no_void_clause_in_time_or_bareboat` turn the enumeration into a proposition and pin it to the voyage section. **Suppletive and mandatory must not be merged**: the former says "you may agree otherwise", the latter says "agreeing otherwise has no effect".

### Eight structural differences between time and bareboat charter

The two sections are not two versions of one institution but two systems with opposite allocations of duty. `time_versus_bareboat_differences` proves all eight at once, each anchored in text:

| Item | Time charter | Bareboat charter | Provision |
|---|---|---|---|
| Crew | supplied by the owner | not supplied | 138 / 153 |
| Possession | the text says only "use" | "possess, use and operate" | 138 / 153 |
| Maintenance | owner takes reasonable steps to restore | charterer maintains and repairs | 142(1) / 156 |
| Insurance | no provision | charterer insures at agreed value and pays | — / 157 |
| Term list | 14 items incl. speed and fuel consumption | 16 items incl. survey, maintenance, insurance, termination | 139 / 154 |
| Sub-charter / transfer | notice suffices | owner's written consent required | 146 / 159 |
| Mortgage over the ship | no restriction | charterer's written consent required | — / 160 |
| Arrears grace | 0 days | more than seven consecutive days | 149 / 161(1) |

The term-list difference is computed, not asserted: `termListed` and `termCount` give 14 (`time_charter_term_count`) and 16 (`bareboat_term_count`), while `speed_and_fuel_only_in_time` and `inspection_maintenance_insurance_termination_only_in_bareboat` assign every distinguishing item. Speed and fuel consumption appear because the owner crews the ship and the charterer cares about performance; survey, maintenance and insurance appear because the charterer keeps the ship up.

### Off-hire: a statutory default rule, and only in time charters

Article 142(2): where the ship does not conform to the agreed seaworthy or other condition and cannot operate normally for **24 consecutive hours**, hire is not payable for the operating time thereby lost, unless the charterer caused the condition. Three results:

1. **The threshold is exactly 24 hours.** `off_hire_needs_full_24_hours` proves 23 hours does not trigger and 24 does; `off_hire_hours_monotone` gives monotonicity in the consecutive duration.
2. **Owner fault is not an element** (`off_hire_is_fault_independent`). This runs independently of the first paragraph's best-efforts duty: where the owner has done everything reasonable and the ship is still unfit, paragraph 1 is not breached (`persisting_unfitness_is_not_maintenance_breach`) yet off-hire still arises. Off-hire is a no-fault remedy, not a breach remedy.
3. **Off-hire relieves only the hire for the operating time thereby lost** — not the whole hire. `off_hire_deduction_conserves_total` proves payable hire plus relief equals hire computed over total time; `off_hire_is_partial_not_full_waiver` proves payable hire stays positive when the off-hire period is shorter than the total.

Its normative status needs two joints, Article 128 and Article 162:

- For time charters the 24-hour rule **is statutory** (Article 142 applies directly) but **only suppletive** (Article 128 admits a different agreement). `off_hire_is_a_default_rule` proves both faces: `offHireEffective true false = true` (statutory absent a different agreement) and `offHireEffective true true = false` (not applicable given one). The correct description is "statutory default rule", not a choice between "statutory" and "contractual".
- For bareboat charters, Article 162's cross-reference list is "Articles 143, 144(1), 151 and 152" and **excludes Article 142**. `off_hire_rule_not_imported` and `off_hire_statutory_only_in_time_charter` prove there is no 24-hour statutory off-hire in bareboat charter. The only statutory off-hire there is Article 161(2): on loss or missing of the ship, hire stops from the day of loss or of the last news, and prepaid hire is refunded pro rata (`bareboat_statutory_off_hire_only_on_loss`); everything else is contractual.

Two further consequences of the closed list: Article 144(2) (prior owner consent for live animals or dangerous goods) is not imported (`dangerous_cargo_consent_not_imported`), and neither is Article 147 (transfer of ownership does not affect the charter) (`ownership_transfer_rule_not_imported`). `import_list_is_exactly_four` fixes the list at four items.

### Bareboat charter and ship security interests

Article 158(2) allocates arrest risk by cause: `arrestLossBearer` assigns ownership disputes and owner debts to the owner and the charterer's own possession, use or operation to the charterer (`owner_bears_arrest_from_title_and_debt`, `charterer_bears_own_operation_arrest`). Cause follows burden, the mirror image of Article 158(1).

Bareboat charter does not change the ranking of maritime liens, ship liens and mortgages: the chapter contains no ranking clause, and Articles 153 ff. transfer possession and operation, not ownership, so the Article 25 exception ("a lien is not extinguished by transfer of ownership") cannot be triggered either. `charterSecurityOrder` reuses `MaritimeShipSecurity.securityPrecedes` directly; `bareboat_does_not_alter_security_order` proves the ranking during a bareboat charter is the same function, `security_rank_independent_of_charter` fixes the four ranks at 0/1/2/3, and `lien_order_survives_bareboat` gives two concrete pairs at judicial sale.

Article 150 must also be separated from Article 30: it covers "cargo and property on board belonging to the charterer and the income from sub-chartering the ship", not the ship itself. `hire_lien_covers_three_targets`, `hire_lien_excludes_third_party_cargo` and `hire_lien_is_not_ship_lien` delimit the scope, and `hire_lien_outside_security_ranking` shows it never enters the four-rank order — the two "liens" are different institutions.

### Arrears, the last voyage, and the hire-purchase clause

Article 149 gives termination for arrears in time charter with no grace period (`time_charter_termination_without_grace`), while Article 161(1) requires "more than seven consecutive days": `day_seven_insufficient` proves day seven does not suffice and `day_eight_sufficient` proves day eight does. `same_default_different_grace` puts 0 and 7 side by side: the same arrears produce different temporal consequences in the two regimes.

The overrun right of Article 152 needs two elements (a reasonable calculation of approximate completion, and possible excess); `overrunHireRate` takes the greater of contract and market rate — `market_rate_dominates` (market higher: market applies), `contract_rate_is_floor` (market not higher: contract applies), `overrun_rate_not_below_contract` (the overrun rate is never below the contract rate).

The hire-purchase clause of Article 163 is "title passes on full payment", which does not conflict with the registration-opposability rule of Article 8: `title_transfer_and_registration_are_distinct_relations` holds both, because the first settles internal attribution and the second opposability to third parties. They are different relations, not contradictory ones.

Two supporting pieces on the state of the ship: return condition is bounded by natural wear (`natural_wear_excluded`, `excessive_wear_breaches`) with repair and compensation as alternatives (`redelivery_remedies_are_alternative`); the charterer's salvage share is "fifty per cent of the balance after deductions", the order of the four deductions being irrelevant (`deduction_order_irrelevant`), while `refund_and_used_are_complementary` and `off_hire_deduction_conserves_total` turn "pro rata" into checkable conservation statements.

### Interpretive gaps found (all registered as `interpretiveGap`, not legislative defects)

1. **Consequences of silence under Article 140(2).** The charterer must notify its decision within 48 hours of the owner's notice; the consequence of missing that window is unstated. `decisionWindowRespected` uses "not later than the 48th hour after notice" (deliberately not `MaritimeCore.hoursElapsed`, which expresses "elapsed" and is monotone, diverging from "still within the window" after the deadline). Three readings give opposite answers on termination and on hire (`silence_reading_gap`).
2. **Whether "other condition" in Article 142(2) covers arrest.** The time-charter section has no allocation clause like Article 158, so whether arrest for owner debts counts is unstated (`arrest_off_hire_readings_diverge`).
3. **Which day fixes the market rate under Article 152.** The redelivery day and the voyage-end day diverge whenever the contract rate is at most the redelivery-day market rate and that rate is below the voyage-end rate (`market_rate_basis_diverges`).
4. **Effect of a mortgage set without the charterer's written consent under Article 160.** Paragraph 2 provides damages only; voidness versus validity-with-damages is unstated (`mortgage_without_consent_readings_diverge`).
5. **Registration of a bareboat charter.** The chapter contains no occurrence of "registration" at all (`chapter_six_mentions_registration` is false for all four sections); Article 127 requires writing only, and Article 8 ties opposability to ownership. The effect of an unregistered bareboat charter against third parties therefore depends on ship-registration rules, and the two readings diverge (`bareboat_registration_readings_diverge`, `no_chapter_six_basis_for_registration`).
6. **Who bears deductions exceeding the salvage award under Article 148.** The balance can go negative and the text does not say who bears it; the truncating reading records zero with the excess borne by nobody (`excess_deduction_is_undetermined`).

### Key theorem index

| Section | Theorems |
|---|---|
| General provisions: writing, and "this chapter is suppletive" | `all_three_kinds_need_writing`, `oral_charter_fails_form`, `chapter_rules_are_default_only`, `default_rule_applies_without_agreement`, `chapter_six_has_one_void_clause`, `no_void_clause_in_time_or_bareboat` |
| Eight structural differences between time and bareboat charter | `time_versus_bareboat_differences`, `time_charter_term_count`, `bareboat_term_count`, `speed_and_fuel_only_in_time`, `inspection_maintenance_insurance_termination_only_in_bareboat` |
| Off-hire: a statutory default rule, and only in time charters | `off_hire_needs_full_24_hours`, `off_hire_hours_monotone`, `off_hire_is_fault_independent`, `persisting_unfitness_is_not_maintenance_breach`, `off_hire_deduction_conserves_total`, `off_hire_is_partial_not_full_waiver`, `off_hire_is_a_default_rule`, `off_hire_rule_not_imported`, `off_hire_statutory_only_in_time_charter`, `bareboat_statutory_off_hire_only_on_loss`, `dangerous_cargo_consent_not_imported`, `ownership_transfer_rule_not_imported`, `import_list_is_exactly_four` |
| Bareboat charter and ship security interests | `owner_bears_arrest_from_title_and_debt`, `charterer_bears_own_operation_arrest`, `bareboat_does_not_alter_security_order`, `security_rank_independent_of_charter`, `lien_order_survives_bareboat`, `hire_lien_covers_three_targets`, `hire_lien_excludes_third_party_cargo`, `hire_lien_is_not_ship_lien`, `hire_lien_outside_security_ranking` |
| Arrears, the last voyage, and the hire-purchase clause | `time_charter_termination_without_grace`, `day_seven_insufficient`, `day_eight_sufficient`, `same_default_different_grace`, `market_rate_dominates`, `contract_rate_is_floor`, `overrun_rate_not_below_contract`, `title_transfer_and_registration_are_distinct_relations`, `natural_wear_excluded`, `excessive_wear_breaches`, `redelivery_remedies_are_alternative`, `deduction_order_irrelevant`, `refund_and_used_are_complementary` |
| Interpretive gaps found (all registered as `interpretiveGap`, not legislative defects) | `silence_reading_gap`, `arrest_off_hire_readings_diverge`, `market_rate_basis_diverges`, `mortgage_without_consent_readings_diverge`, `chapter_six_mentions_registration`, `bareboat_registration_readings_diverge`, `no_chapter_six_basis_for_registration`, `excess_deduction_is_undetermined` |

### Sources and model registration

| Module | Law identity | Edition | Registered provisions | Theorems |
|---|---|---|---|---|
| `MaritimeShipCharter.lean` | `maritime_law` | 2025-10-28 | Articles 8, 30, 127, 128, 138–152, 153–163 | 122 |

The primary source is Article 142 (off-hire); the other 29 articles are registered as `supporting`. `moduleJudgments` registers 78 substantive judgments, and `statuteModel`'s model value is exactly that tuple, so sources and judgments close over one dependency closure.

### Not modeled

Articles 129–137 (voyage charter) are not rebuilt; their rights and duties refer to Chapter IV, already covered by `MaritimeCargoCarriage`. Behavioural standards ("safe port", "due diligence", "reasonable measures", "reasonable calculation") and fact findings are external facts. The substantive requirements for registering a bareboat charter belong to ship-registration rules, absent from this chapter. Salvage-award computation belongs to Chapter IX; this module takes only the deductions and the fifty per cent of Article 148. The doctrinal debate over possession in a time charter is outside the text, so the model records only what the articles state.
