## Heroes and Martyrs Protection Law Art. 20: Social Participation in Protection and Tax Preference for Donations

Article 20 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) encourages participation through public welfare activities and provides that natural persons, legal persons and unincorporated organisations donating property for heroes/martyrs protection enjoy tax preference according to law.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 20(1) (social participation) | Encourage participation through public welfare ∧ participate in protection work → paragraph 1 holds. | `art20_social_participation_iff`, `art20_social_participation_negated_iff`, `art20_social_participation_edges` |
| Art. 20(2) (donation tax preference) | Not donate for protection ∨ enjoy tax preference per law → paragraph 2 holds. | `art20_donation_tax_preference_iff`, `art20_donation_tax_preference_negated_iff`, `art20_donation_tax_preference_edges` |

**Not included.** Specific findings on public welfare activities, participation, donations and tax preference are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第020条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-social-participation-tax.json`](../../../../data/semantic_coverage/heroes-martyrs-social-participation-tax.json).
