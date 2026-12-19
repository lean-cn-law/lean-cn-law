## Maritime Law Chapter 12 Oil Pollution Damage: Strict Liability, Closed Exemptions, Independent Tonnage Limit and the Article 239 Fusion

Chapter 12 (Articles 225–239, 15 articles, a whole new chapter inserted by the 2025 revision) is formalised in `MaritimeOilPollution.lean` (61 theorems), covering all 15 articles. The chapter has three sections: general provisions (Articles 225–230), oil pollution damage from ships carrying oil in bulk (Articles 231–236), and fuel oil pollution damage (Articles 237–239).

### Scope and heads of recoverable damage (Article 225)

`withinChapterScope` records the territorial scope of the sea areas under PRC jurisdiction and navigable waters connected with the sea. The four heads of recoverable damage in Article 225(2) are enumerated by `OilDamageHead` (property damage outside the ship and consequential loss of income; costs of preventive measures and loss caused by them; loss of income from ecological damage; costs of reasonable restoration measures already or to be taken). `oilDamageHeadList` is a closed list: `oil_damage_head_list_has_four` proves it has exactly four entries and `every_oil_damage_head_listed` proves the four exhaust the enumeration.

### Strict liability, three exemptions and victim fault (Article 226)

`ownerLiableForOilDamage` returns true whether or not the owner is at fault; `owner_liable_regardless_of_fault` establishes **strict liability without fault**.

`OilExemptionGround` enumerates the three exemptions: war, armed conflict, terrorist activity or irresistible natural disaster; intentional act of a third party; negligence or other wrongful act of the department responsible for lighthouses or other navigational aids in the performance of its duties. `exemption_ground_list_has_three` proves the list has exactly three entries and `every_exemption_ground_listed` proves it is exhaustive — a **closed list with no residual catch-all**. `ownerExemptFromOilLiability` conjoins the three textual requirements (ecological damage; timely and reasonable measures taken; damage still unavoidable); `exemption_requires_ecological_damage`, `exemption_requires_timely_reasonable_measures` and `exemption_requires_unavoidable` prove that dropping any requirement defeats the exemption — the three grounds operate only within ecological damage.

`VictimFaultDegree` (no fault, partial fault, full fault) and `victimFaultReducesLiability` carry Article 226(3): where the damage is wholly or partly caused by the victim's fault, liability to that victim may be wholly or partly excused (`victim_fault_full_or_partial_reduces`, `no_victim_fault_no_reduction`).

### Independent tonnage limit: `oilTonnageLimit` (Article 233)

- **4.51 million** (`oilLimitBase = 4510000`): the per-incident base limit for ships of **5000 gross tons or less**; above 5000 tons, the excess over 5000 tons adds **631** SDR per ton (`oilLimitPerTon`).
- **89.77 million** (`oilLimitCap = 89770000`): the **cap in any case**, not a second tier. `oilTonnageLimit tons = min (4510000 + 631 * (tons - 5000)) 89770000`, defined for all tonnages using truncated Nat subtraction.
- **Cap threshold**: `oil_limit_140118_below_cap` (140,118 tons → 89,769,458) and `oil_limit_140119_cap` (140,119 tons → 89,770,000), combined in `oil_limit_cap_threshold_is_tight` to prove 140,119 tons is the first capped tonnage; `oil_limit_capped_from_threshold` proves every larger tonnage is capped.
- **Monotonicity and piecewise linearity**: `oil_limit_monotone`; `oil_limit_linear_within_tier` proves `limit b = limit a + 631 * (b - a)` below the cap; `oil_limit_at_or_below_threshold` proves every ship of 5000 tons or less gets 4510000. `oilLimitRmbFen` reuses `MaritimeCore.sdrToRmbFen` and `oil_limit_rmb_monotone` keeps monotonicity after conversion.
- **Two independent limit systems**: Article 217(2) excludes Section 2 oil pollution claims from the Chapter 11 general limitation (`section_two_oil_claim_excluded_from_general_limit`). `oil_limit_independent_of_general_limit` compares the numbers: at 5000 tons the oil limit is 4,510,000 against the general non-personal-injury limit of 2,200,000; at 140,119 tons, 89,770,000 against 38,223,800; `general_limit_can_exceed_oil_cap` proves that at 500,000 tons the general limit of 110,200,000 exceeds the oil cap. Each system has its own formula and neither substitutes for the other.

### Conduct bar and joint liability (Articles 227, 228)

`ownerOilLimitationAvailable` makes intent or recklessness with knowledge that damage would probably result the bar (`oil_limitation_bar_iff` proves the contrast). `jointAndSeveralOilLiability` records joint and several liability of two or more ships for damage that cannot reasonably be separated (`two_or_more_ships_joint_liability`); `liableOwnerOilCap` still returns `oilTonnageLimit` for every tonnage and `joint_liability_keeps_oil_limitation` proves joint liability does not alter the claimed owner's oil limit.

### Scope of Sections 2 and 3, definitions, exempt persons (Articles 231, 232, 237, 238)

`sectionTwoCoversBulkOilCarriage` (bulk oil carriage falls under Section 2), `isSectionTwoOil` (persistent hydrocarbon mineral oil, including lubricating oil), `sectionThreeCoversFuelOil` (non-persistent fuel oil of Section 2 ships and fuel oil of other ships; `section_three_covers_non_persistent_or_other_ship_fuel` checks three combinations), `isFuelOil` (hydrocarbon mineral oil used as ship fuel, including lubricating oil), and `fuelOilOwnerProvisionsApply` (owner provisions extend to the bareboat charterer, operator and manager; `fuel_oil_owner_provisions_extend_to_charterer_operator_manager`).

The six exempt persons in Article 232 (Section 2) and Article 238 (Section 3) are enumerated by `SectionTwoExemptPerson` and `SectionThreeExemptPerson` (item 3 in Section 3 is the voyage or time charterer). `sectionTwoExemptPersonList` and `sectionThreeExemptPersonList` are closed lists: `section_two_exempt_person_list_has_six`, `every_section_two_exempt_person_listed`, `section_three_exempt_person_list_has_six`, `every_section_three_exempt_person_listed` prove six entries and exhaustiveness. Both provisos are identical in structure: `exemptPersonShielded` conjoins "on the list" with "no own intent or recklessness"; three tests (`listed_person_without_own_intent_is_shielded`, `listed_person_with_own_intent_or_recklessness_bears_liability`, `unlisted_person_not_shielded`) fix the exception.

### Article 239 fusion

`fuelOilLimitUsesChapter11` records that fuel oil pollution limits follow Chapter 11. Article 239(2) places fuel oil pollution damage and other limitable damage under Article 216 "within the same limit of liability" — the **fusion**: `fuelOilPropertyLimit tons = nonPersonalInjuryTonnageLimit tons` (property-type fuel oil damage carried by the non-personal-injury limit), `fusedLimitPayout limit f o = min limit (f + o)`, and `fuel_oil_and_other_claims_fuse_into_same_limit` proves both classes are aggregated and capped by the single limit. `fuel_oil_claim_not_under_oil_tonnage_limit` proves fuel oil pollution does not use the independent Article 233 oil limit (5000 tons: general limit 2,200,000 vs oil limit 4,510,000). **Conclusion: fuel oil pollution (Section 3) joins the Article 219 general limit system under Chapter 11, and does not enter the independent oil limit of Article 233.**

### Compulsory insurance, direct action and insurer defences (Article 229)

`ownerMustInsureOrGuarantee` records the duty to insure pollution liability or obtain financial security; `directActionAgainstInsurer` records the direct action against the liability insurer or financial guarantor (`direct_action_available`). `insurerOilLiabilityCap` selects the Article 233 oil limit or the Article 239 (Chapter 11) limit according to the damage type, with `insurer_liable_within_oil_or_fuel_limit` proving the insurer's liability does not exceed either limit. `insurerMayInvokeOilLimitation` returns true regardless of whether the owner has lost the limitation right; `owner_lost_limitation_insurer_still_can_limit` proves the owner's loss does not affect the insurer. `insurerIntentDefence` carries the owner's intentional-damage defence (`insurer_intent_defence_requires_owner_intent`); among the three `OwnerDefenceReason` cases bankruptcy and liquidation cannot be invoked (`insurer_cannot_invoke_bankruptcy_or_liquidation`) while other owner defences can (`insurer_may_invoke_other_owner_defences`). The insurer's use of the owner's defences against a third party, with bankruptcy and liquidation expressly excluded, is comparable to the double-insurance contribution structure of Article 56 of the Insurance Law.

### Limitation fund and recourse (Articles 230, 234–236)

`oilFundRequiredToInvokeLimitation` records that invoking the Section 2 limit requires constituting a fund (`invoking_oil_limitation_requires_fund`); `OilFundEstablisher` (owner, insurer, financial guarantor) and `fundDeemedByAll` record that a fund constituted by any responsible person is deemed constituted by all (`any_responsible_party_fund_deemed_by_all`); `oilFundAmount limit interest = limit + interest` with `oil_fund_exceeds_limit`; `securityBarred` records that arrest is barred once a fund is constituted and the owner is entitled to limit (`fund_bars_security_when_owner_entitled`); `subrogatedClaim = min paidAmount claimAmount` with `subrogation_limited_to_paid_amount` carries pre-distribution payment subrogation; `fundDistributionRank` places prevention measure claims in the same rank (`prevention_measures_equal_standing`); pro rata distribution reuses `MaritimeCore.proRataNumerator` and `numerator_conserve` (`oil_fund_distribution_numerators_conserve`). `ownerRecourseAgainstThirdPartyPreserved` records that Article 230 recourse is unaffected.

### Interpretive gap and modelling boundaries

1. **`interpretiveGap`**: the parenthetical in Article 229(2) ("not exceeding the limits of Articles 233 and 239") leaves unresolved how the personal-injury and non-personal-injury limits apply to fuel oil claims, because Article 239 itself only refers to Chapter 11. This module carries property-type fuel oil damage by the non-personal-injury limit (`fuelOilPropertyLimit`) and leaves personal injury to Article 219(1); the choice is registered as an interpretive gap.
2. "Wholly caused by", "intentional act of a third party", "negligence or other wrongful act of the department", "cannot reasonably be separated" (Article 228), and "relevant State regulations" (Article 229) are external facts or delegated legislation, recorded as booleans or external inputs.
3. The identities of the persons in Articles 232 and 238, whether a salvor acted with the owner's consent or under a competent authority's order, and whether a person "provides services to the ship", are external facts.
4. The security-release procedure of Article 235 and the exercise of subrogation under Article 236 are not expanded; the State oil pollution compensation fund system of Article 229 is recorded as a statutory source only and not quantified.
5. Amounts are integer SDR units and tonnages integer gross tons; the oil limit formula is defined for all natural tonnages, with the base carried below 5000 tons only for total-function completeness.

### Legal source and model registration

| Module | Source ID | Edition | Registered articles | Theorems |
|---|---|---|---|---|
| `MaritimeOilPollution.lean` | `maritime_law` | 2025-10-28 | Articles 225–239 | 61 |

The main source is Article 233 (independent oil pollution tonnage limit); the other fourteen articles are registered through `statuteModel.supporting` as `relatedProvision`. `moduleJudgments` registers 42 substantive judgments (all 42 `@[legal_model]` definitions are in the tuple), and the model value is that tuple, so source and judgments close over the same dependency closure. The fifteen `statuteText` quotations are taken verbatim from `corpus/maritime_law.md`.
