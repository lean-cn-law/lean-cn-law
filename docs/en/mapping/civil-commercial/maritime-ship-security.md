## Ranking of ship security interests under the Maritime Law, and the shared kernel

Modules `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore` and `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity`, namespaces `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore` and `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipSecurity`.

Apart from Chapter XI, the Maritime Law gives three independent ranking rules for security interests competing over one ship: Article 19 for mortgages, Article 23 for maritime liens, and Article 30(3) for possessory liens. Only the three together yield the complete order of payment. This batch lands `MaritimeCore.lean` (shared kernel, 30 theorems) and `MaritimeShipSecurity.lean` (ship security interests, 77 theorems).

### Consent to mortgage a co-owned ship (Article 16)

Unless the co-owners agree otherwise, `mortgageConsentOk` selects the threshold by form of ownership. If two of three owners consent, they meet the threshold for ownership in equal shares but fall short of unanimity for joint ownership (`by_shares_need_not_be_unanimous`).

- Ownership by shares: `bySharesConsentOk` requires `0 < approvedDen` and `2 * approvedDen ≤ 3 * approvedNum` (`by_shares_consent_iff`). One third and one half fall short; exactly two thirds suffices. A zero denominator returns `false` for every numerator (`by_shares_zero_denominator_fails`).
- Joint ownership: `jointConsentOk` requires `0 < total` and `approved = total` (`joint_consent_iff`). All owners must consent; one missing consent defeats the application. A count of zero owners cannot establish unanimity and returns `false` (`joint_no_owner_fails`).

### Total order over the four kinds of security interest

`securityRank` assigns one rank each: maritime lien 0, ship lien 1, registered mortgage 2, unregistered mortgage 3. The first three levels come directly from Article 30(3) ("a ship lien is paid before a ship mortgage and after a maritime lien") and Article 19(2) ("registered ones are paid before unregistered ones"); the fourth is the pro-rata rule of Article 19(3).

The three properties of a total order are settled one by one: `security_precedes_irrefl` rules out reflexivity, `security_precedes_asymm` rules out symmetry, and `security_precedes_trans` inherits transitivity from `Nat.lt_trans` on ranks. `security_precedes_total` gives three exhaustive branches — a before b, the same kind, or b before a; `security_comparable` narrows this to "two distinct kinds always have an order", which is the positive statement of "total order rather than partial order": no pair is neither before, nor after, nor of the same rank. `security_strict_total` strengthens it: for distinct kinds exactly one branch holds.

The pairwise result is `four_kind_order`, with three pointwise corollaries: `maritime_lien_first`, `ship_lien_between`, and `registered_before_unregistered_kind`.

### The fourth kind is not ranked; it shares pro rata

Unregistered mortgages have no order between them — Article 19(3) gives pro-rata payment by secured claim, not ranking. `unregistered_no_priority` proves that two unregistered mortgages precede neither one another, and `unregistered_shares_ignore_time` proves their numerators depend only on claim amounts, never on registration time. Strictly then, the four-part structure is "three payment layers plus one intra-layer pro-rata rule": the first three order, the fourth apportions. Reading the fourth as a ranking would turn Article 19(3) into a variant of Article 19(1).

### Within a layer, time orders again

Article 19(1) orders registered mortgages among themselves by registration time, so the complete position is not a single rank but a pair "rank × time within the layer": `payoutKey` builds the key and `keyPrecedes` gives the lexicographic order. Two complementary results follow: `key_class_dominates_time` (across layers registration time is irrelevant — a maritime lien does not fall behind because a mortgage was registered earlier) and `key_same_class_uses_time` (within a layer the earlier registration is paid first). `key_precedes_total` proves the lexicographic order on this pair is still total.

### Expenses paid first are a deduction in the distribution function

Article 24 requires litigation costs, preservation, auction and distribution costs, and other common-benefit expenses to be paid out of the proceeds first. `distributableProceeds` defines distributable proceeds as proceeds minus expenses, with `fees_reduce_pool` and `fees_exhaust_pool` as the two boundaries. Because the deduction happens before layering, expenses are subject to no ranking at all (`prior_total_maritime_lien` shows the first layer has no prior claims, so its available amount is the post-deduction proceeds itself).

Layer-by-layer payment uses four functions: `kindTotal` (total claims in a layer), `priorTotal` (total claims ahead of it), `layerAvailable` (available balance in the layer), and `layerPaid` (amount actually paid, the smaller of layer total and balance). The central counterexample is `later_layers_zero_not_proportional`: when first-layer claims exhaust the proceeds, the ship lien and both mortgage classes drop to zero — later claims are zeroed, not reduced pro rata across layers. Pro-rata sharing happens only inside one layer, captured by `layer_takes_all_available_when_insufficient` and `layer_full_when_sufficient`.

### Inside maritime liens: base order, proviso, and intra-group rules

Article 23(1) gives the base order (items 1 to 5 of Article 22); the proviso moves item 4 (salvage) to the front when it occurred after items 1 to 3. Paragraph 2 gives intra-group rules: items 1, 2, 3 and 5 share pro rata with no order among them, while for item 4 the later claim is paid first.

`lienItemBaseRank` and `lienItemEffectiveRank` give the base and effective orders. `salvage_moves_to_front` and `salvage_stays_third` are the two sides of the proviso, `tort_property_always_last` fixes item 5 last, and `other_items_keep_order` and `injury_before_dues` show the proviso moves only salvage without disturbing items 1 to 3. `lien_items_are_totally_ordered` proves the five effective ranks are pairwise distinct (a permutation of 0 to 4), so maritime liens are internally totally ordered as well.

That the intra-group rules are not structurally uniform is the point: `two_group_regimes_differ` sets pro-rata against reverse chronology, `salvage_group_later_first` states reverse chronology (the earlier claim is paid later), and `pro_rata_group_has_no_order` shows that under pro-rata neither precedes the other. **Inter-group and intra-group rules differ in structure and cannot share one implementation.**

### Interpretive gaps found

**Two registered mortgages registered at the same time** (`same_registration_time_is_gap`): Article 19(1) only says by order of registration time, and the pro-rata rule of Article 19(3) covers only unregistered mortgages. When the times coincide neither applies, and paragraph 1 yields no unique order. This is a coverage gap rather than a self-contradiction, so it is registered as an `interpretiveGap`, not a `legislativeDefect`.

**The quantifier in the Article 23 proviso** (`hook_quantifier_readings_diverge`): the proviso reads "occurred after items 1 to 3". The universal reading (later than all three) makes the order unique; the existential reading (later than any one of them) yields a cycle — salvage before port dues, port dues before wages, wages before salvage. The module models the universal reading and proves the divergence as a comparable proposition. With times (wages 1, injury 3, port dues 5, salvage 4) the universal reading does not trigger while the existential one does, so the two readings answer "does salvage move to the front" oppositely.

### Shared kernel: which parts are substantive, which are tooling

`MaritimeCore.lean` has four parts: calculation unit and conversion, period algebra, pro-rata allocation, and ranking abstraction. Labelling follows one question: would changing this definition change the statutory conclusion?

The four `legal_model` functions are substantive: `sdrToRmbFen` encodes Article 306 sentence 2 (RMB amount = RMB fen per SDR × number of SDRs); `periodElapsed` encodes the test for "a full year" or "a full sixty days" (start plus period not later than the day); `proRataNumerator` encodes pro-rata payment under Article 19(3), Article 23(2) and elsewhere (numerator = pool × weight); `outranks` encodes "paid before". Five more are substantive on the same test: `calcUnitIsSdr`, `convertAt`, `hoursElapsed`, `suspendedExpiry`, `totalWeight`.

The `legal_auxiliary` declarations carry external facts or identifiers: `SdrRate` (the rate is published by the IMF and the article fixes no figure), `ConversionDate`, `Weighted`, `Rank`, `PeriodUnit`, plus the conservation lemmas. The test: swap the representation and the statutory conclusion is unchanged; change `sdrToRmbFen` into a division or move the conversion date, and Article 306's conclusion changes at once.

The most substantive period result is `bar_on_suspension_is_effective`: were suspension allowed, the expiry day would necessarily move, so "suspension allowed with the postponed date as expiry" cannot hold together with Article 28(2)'s prohibition. That turns a prohibitory sentence from a comment into a checkable incompatibility.

### Key theorem index

| Section | Theorems |
|---|---|
| Consent to mortgage a co-owned ship (Article 16) | `by_shares_consent_iff`, `by_shares_zero_denominator_fails`, `one_third_approval_fails`, `exactly_two_thirds_passes`, `half_fails`, `joint_consent_iff`, `joint_no_owner_fails`, `joint_requires_all`, `joint_missing_one_fails`, `by_shares_need_not_be_unanimous` |
| Total order over the four kinds of security interest | `security_precedes_irrefl`, `security_precedes_asymm`, `security_precedes_trans`, `security_precedes_total`, `security_comparable`, `security_strict_total`, `four_kind_order`, `maritime_lien_first`, `ship_lien_between`, `registered_before_unregistered_kind` |
| The fourth kind is not ranked; it shares pro rata | `unregistered_no_priority`, `unregistered_shares_ignore_time` |
| Within a layer, time orders again | `key_class_dominates_time`, `key_same_class_uses_time`, `key_precedes_total` |
| Expenses paid first are a deduction in the distribution function | `fees_reduce_pool`, `fees_exhaust_pool`, `prior_total_maritime_lien`, `later_layers_zero_not_proportional`, `layer_takes_all_available_when_insufficient`, `layer_full_when_sufficient` |
| Inside maritime liens: base order, proviso, and intra-group rules | `salvage_moves_to_front`, `salvage_stays_third`, `tort_property_always_last`, `other_items_keep_order`, `injury_before_dues`, `lien_items_are_totally_ordered`, `two_group_regimes_differ`, `salvage_group_later_first`, `pro_rata_group_has_no_order` |
| Interpretive gaps found | `same_registration_time_is_gap`, `hook_quantifier_readings_diverge` |
| Shared kernel: which parts are substantive, which are tooling | `bar_on_suspension_is_effective` |
| Shared kernel theorems (calculation unit, period algebra, and pro-rata conservation) | `calc_unit_is_sdr`, `conversion_depends_on_base_day`, `empty_list_no_numerator`, `empty_pool_no_allocation`, `hours_boundary`, `hours_not_elapsed_before`, `mul_sum_weight`, `not_outranks_iff`, `numerator_conserve`, `numerator_double`, `outranks_asymm`, `outranks_irrefl`, `outranks_strict_total`, `outranks_total`, `outranks_trans`, `period_boundary`, `period_elapsed_iff`, `period_monotone_day`, `period_monotone_duration`, `period_not_elapsed_before`, `sdr_add`, `sdr_monotone`, `sdr_mul_comm`, `sdr_strict_monotone`, `sdr_zero`, `single_item_numerator`, `suspended_expiry_not_before`, `suspension_moves_expiry`, `totalWeight_cons` |

### Source and model registration

| Module | Law identity | Edition | Registered provisions | Theorems |
|---|---|---|---|---|
| `MaritimeCore.lean` | `maritime_law` | 2025-10-28 | Articles 19, 23, 28, 30, 306 | 30 |
| `MaritimeShipSecurity.lean` | `maritime_law` | 2025-10-28 | Articles 12, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 32 | 77 |

`MaritimeCore` takes Article 306 as primary source and Articles 19, 23, 28, 30 as `supporting`; `MaritimeShipSecurity` takes Article 19 as primary and the other fourteen as `supporting`. Their `moduleJudgments` register 9 and 34 substantive judgments respectively, and the model value of `statuteModel` is exactly that tuple, so source and judgments close over one dependency closure.

### Not modelled

Article 11 (definition of ship mortgage) serves as the type interface filled by the creation requirements of Article 12; the registration items of Article 13, the construction-stage registration documents of Article 14, the compulsory insurance duty of Article 15, the definition of maritime lien in Article 21, the accessory transfer in Article 26, and the Chapter XI boundary in Article 29 are left to other modules of this batch or the next. Registry review standards, arrest and auction procedure (Article 27 is registered as a Boolean requirement; the procedure itself belongs to the Special Maritime Procedure Law), and limitation of liability (Article 29 expressly excludes Chapter XI's effect on this chapter) are external facts or other law, and are not rebuilt here.
