## Sports Law Art. 78: social forces developing sports, donations and sponsorships

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 78: the State encourages social forces to develop the sports cause, encourages donations and sponsorships for the sports cause, and protects the lawful rights and interests of participants; those supporting the sports cause through property donations and other means enjoy tax preferential policies and other policies according to law.

Module `CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`, namespace `CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 78(1) | Encourage social forces to develop sports ∧ encourage donations/sponsorships ∧ protect participants' lawful rights/interests → Article 78 satisfied. | `art78_social_forces_donations_iff`, `art78_social_forces_donations_negated_iff`, `art78_social_forces_donations_edges` |
| Article 78(2) (supporting) | Supporters via property donations enjoy tax incentives per law; article and paragraph pinned by theorem. | `art78_social_forces_donations_iff`, `art78_supporting_provision` |

**Outside this module.** The assessment of social forces, donations/sponsorships, rights protection and tax incentives — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 78 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialForcesDonations.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第078条.md`; national coverage entries are in [`data/semantic_coverage/sports-social-forces-donations.json`](../../../../data/semantic_coverage/sports-social-forces-donations.json).
