## Family Education Promotion Law Art. 12: donations, volunteer services and commendation/rewards

The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01), Article 12: the State encourages and supports natural persons, legal persons and unincorporated organizations in donating or providing volunteer services to family education, and gives tax preferences according to law to those meeting conditions; the State commends and rewards organizations and individuals making outstanding contributions to family education work according to relevant provisions.

Module `CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`, namespace `CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`. Distinct from the existing `FamilyEducation` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12(1) | Encourages/supports donation or volunteer service ∧ tax preference for qualifying per law → Article 12(1) satisfied. | `art12_donation_volunteer_iff`, `art12_donation_volunteer_negated_iff`, `art12_donation_volunteer_edges` |
| Article 12(2) | Organizations/individuals make outstanding contributions ∧ commendation/rewards per provisions → Article 12(2) satisfied. | `art12_commendation_reward_iff`, `art12_commendation_reward_negated_iff`, `art12_commendation_reward_edges` |

**Outside this module.** The assessment of donations/volunteer service, tax preference conditions, outstanding contributions and commendation/rewards — all determined by external norms or facts.

**Scope note.** Article 12 is verified in two paragraphs, each a two-way conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.DonationAndCommendation.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_06_028/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/family-education-donation-commendation.json`](../../../../data/semantic_coverage/family-education-donation-commendation.json).
