## Ship ownership under the Maritime Law: the four powers, registration against good faith, finance leases and vessels under construction

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership`.

Section 1 of Chapter II, "Ownership of Ships" (Articles 7–10, 4 articles), lands `MaritimeShipOwnership.lean` (34 theorems). This module fills a coverage gap: the fifteen earlier maritime modules cited Articles 7–10 without modelling them as a dedicated topic. Article 8 appeared only as a docstring cross-reference in `MaritimeShipCharter`; Article 13 (mortgage) belongs to `MaritimeShipSecurity`; Article 4 (registration for nationality) is already in `MaritimeBasic`. There is no overlap.

### Article 7: the four powers are a conjunction, not a menu

`OwnershipPowers` carries possession, use, income and disposition as four Bool facts; `ownsShip` takes their conjunction. `ownership_needs_all_four` gives the biconditional, `all_four_powers_yield_ownership` the sufficient case, and `ownership_fails_if_any_power_missing` proves all four failure cases at once: lacking any one power is not ownership in the sense of the article. The text lists the four powers with commas, without "or", so they are cumulative constitutive elements, not an optional bundle.

### Article 8(1): registration is not a validity requirement; registration governs opposability

All four changes (creation, change, transfer, extinction) are marked as requiring registration by `ownershipChangeRequiresRegistration`; `all_four_ownership_changes_need_registration` and `no_ownership_change_is_exempt` prove there is no exempt kind.

Registration and opposability split into two propositions:

- `ownershipChangeEffective` is constantly true: an unregistered change is still effective between the parties (`registration_is_not_validity_requirement`, `unregistered_change_still_effective_but_unopposable`);
- `ownershipMayOpposeGoodFaithThirdParty registered goodFaith := registered || !goodFaith`: an unregistered owner cannot oppose a good-faith third party (`unregistered_cannot_oppose_good_faith`), a registered one can (`registered_can_oppose_good_faith`), and an unregistered owner may still oppose a third party who is not good faith (`unregistered_may_oppose_bad_faith`). The full characterization is `opposable_iff_registered_or_not_good_faith` and `opposable_against_good_faith_iff_registered`.

"Not registered, may not oppose a good-faith third party" is an implication; the determination of good faith (time, knowledge, proof) is not supplied by the article and enters as an external Bool fact. This is the standard opposability model rather than a validity model; the text itself says only "shall register" plus "may not oppose", and the module makes that two-layer structure explicit.

### Article 8(2): the lessor's two remedies are alternatives

- The lessor's ownership follows the same registration-opposability rule: `financeLeaseLessorMayOpposeGoodFaithThirdParty` wraps `ownershipMayOpposeGoodFaithThirdParty`; `finance_lease_lessor_registration_rule` proves unregistered cannot oppose a good-faith third party and registered can;
- The charterer's duty to pay rent is `financeLeaseRentDuty`, constantly true (`finance_lease_charterer_must_pay_rent`); it is not extinguished by the lessor's non-registration;
- Trigger: `financeLeaseArrearsRemedyTrigger` is the conjunction of demanded, reasonable period elapsed and still unpaid; `finance_lease_remedy_trigger_iff` gives the biconditional and `finance_lease_no_remedy_before_conditions` proves that missing any condition yields no remedy;
- Remedies: `FinanceLeaseRemedy` enumerates claiming all rent and rescinding and repossessing the ship; `lessorMayChoose` returns the same trigger for both. `finance_lease_remedies_share_trigger` proves their symmetric standing, and `finance_lease_two_remedies_are_electable` proves both are electable once the trigger holds. The text connects them with "may also" (也可以), so they are **elective alternatives**, not cumulative remedies and not ranked in sequence.

### Article 8(3): writing for a transfer

`transferWritingRequired written := written` tests only whether the contract is in writing: `written_transfer_satisfies_form`, `oral_transfer_fails_form` and `transfer_writing_requirement_iff` prove the written form satisfies, an oral transfer does not, and the form requirement is exactly writing.

### Article 9: co-ownership registration and the three classes of enquirers

Eligible co-owners are of three kinds (legal persons, unincorporated organizations, natural persons), enumerated by `CoOwnerKind`; `coOwnerKindEligible` is true for all three (`all_three_coowner_kinds_eligible`). Co-ownership is decided by headcount: `isCoOwnedShip ownerCount := 2 ≤ ownerCount` ("two or more" includes two). `coownership_registration_required` proves registration is required when the count is at least two, and `single_owner_is_not_coowned` proves a sole owner does not trigger co-ownership registration. Unregistered co-ownership likewise cannot oppose a good-faith third party (`unregistered_coownership_cannot_oppose_good_faith`).

Enquiry subjects are of three kinds: `OwnershipQuerySubject` enumerates the ship's right holder, an interested party and the relevant state organ; `mayQueryOwnershipRegister` is true for all three (`all_three_query_subjects_may_query`, `query_right_held_by_all_three_subjects`). The paragraph treats all three alike as "may enquire in accordance with law"; it **does not provide** for differences in scope or procedure among them, so the module models a uniform permission and leaves the conditions of "in accordance with law" as external facts.

### Article 10: ownership of a ship under construction — conditional priority

`ConstructionAgreement` separates clear agreement, absence of agreement and unclear agreement; `ConstructionOwner` separates the shipbuilder from other parties. `constructionShipOwner` implements the conditional priority:

```
constructionShipOwner clear agreed   = agreed
constructionShipOwner absent agreed  = .shipbuilder
constructionShipOwner unclear agreed = .shipbuilder
```

`clear_agreement_controls` proves a clear agreement controls; `absent_or_unclear_goes_to_shipbuilder` proves both absence and unclarity vest ownership in the shipbuilder; `construction_owner_cases` gives the three branches; `agreement_prevails_only_when_clear` proves that a non-shipbuilder agreed owner can arise only under a clear agreement (unclear equals absent).

### Interpretive gaps found

- The length of the "reasonable period" in Article 8(2) is not fixed; it enters as the external fact `reasonablePeriodElapsed`, with no number of days assumed;
- "Unregistered" in that paragraph does not identify ownership registration or finance-lease registration; modelled as the same ship-ownership registration as paragraph 1;
- Article 9(2) does not fix the conditions or procedure of "enquire in accordance with law" or whether the three classes differ in scope;
- Article 10 does not prescribe a form for the ownership agreement on a vessel under construction, nor a test for "unclear";
- The test for "good faith" in Article 8(1) (time, knowledge, proof) is not in the text.

All of these are normative blanks (`interpretiveGap`) or external facts, not legislative defects.

### Key theorem index

| Section | Theorems |
|---|---|
| Article 7: the four powers are a conjunction, not a menu | `ownership_needs_all_four`, `all_four_powers_yield_ownership`, `ownership_fails_if_any_power_missing` |
| Article 8(1): registration is not a validity requirement; registration governs opposability | `all_four_ownership_changes_need_registration`, `no_ownership_change_is_exempt`, `registration_is_not_validity_requirement`, `unregistered_change_still_effective_but_unopposable`, `unregistered_cannot_oppose_good_faith`, `registered_can_oppose_good_faith`, `unregistered_may_oppose_bad_faith`, `opposable_iff_registered_or_not_good_faith`, `opposable_against_good_faith_iff_registered` |
| Article 8(2): the lessor's two remedies are alternatives | `finance_lease_lessor_registration_rule`, `finance_lease_charterer_must_pay_rent`, `finance_lease_remedy_trigger_iff`, `finance_lease_no_remedy_before_conditions`, `finance_lease_remedies_share_trigger`, `finance_lease_two_remedies_are_electable` |
| Article 8(3): writing for a transfer | `written_transfer_satisfies_form`, `oral_transfer_fails_form`, `transfer_writing_requirement_iff` |
| Article 9: co-ownership registration and the three classes of enquirers | `all_three_coowner_kinds_eligible`, `coownership_registration_required`, `single_owner_is_not_coowned`, `unregistered_coownership_cannot_oppose_good_faith`, `all_three_query_subjects_may_query`, `query_right_held_by_all_three_subjects` |
| Article 10: ownership of a ship under construction — conditional priority | `clear_agreement_controls`, `absent_or_unclear_goes_to_shipbuilder`, `construction_owner_cases`, `agreement_prevails_only_when_clear` |

### Source and model registration

| Module | Law identity | Edition | Registered provisions | Theorems |
|---|---|---|---|---|
| `MaritimeShipOwnership.lean` | `maritime_law` | 2025-10-28 | Articles 7, 8, 9, 10 | 34 |

Article 7 is the primary source; Articles 8, 9 and 10 are registered as `supporting`. `moduleJudgments` registers 16 substantive judgments (`coveredArticleCount`, `coveredArticle`, `ownsShip`, `ownershipChangeRequiresRegistration`, `ownershipMayOpposeGoodFaithThirdParty`, `ownershipChangeEffective`, `financeLeaseArrearsRemedyTrigger`, `lessorMayChoose`, `financeLeaseRentDuty`, `financeLeaseLessorMayOpposeGoodFaithThirdParty`, `transferWritingRequired`, `coOwnerKindEligible`, `isCoOwnedShip`, `coOwnershipRequiresRegistration`, `mayQueryOwnershipRegister`, `constructionShipOwner`), and the value of `statuteModel` is exactly that tuple, so source and judgments close over one dependency closure.

### Not modelled

Registry review standards and registration procedure, enquiry procedure, formation and validity of finance-lease contracts (general contract law), the ship-status test itself (reuses `MaritimeBasic.Ship`/`isShip`), and period algebra and SDR conversion (reuses `MaritimeCore`) are not rebuilt here; they are external facts, other law or the shared kernel.
