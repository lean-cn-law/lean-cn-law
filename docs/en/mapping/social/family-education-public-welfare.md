## Family Education Promotion Law Art. 10: public welfare family education service activities

The Family Education Promotion Law of the PRC (`cn_06_028`, adopted 2021-10-23, effective 2022-01-01), Article 10: the State encourages and supports enterprises, public institutions, social organizations and individuals in lawfully carrying out public welfare family education service activities.

Module `CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`, namespace `CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`. Distinct from the existing `FamilyEducation` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 10 (public welfare services) | Eligible entities carry out public welfare services per law ∧ State encourages and supports → Article 10 satisfied. | `art10_public_welfare_services_iff`, `art10_public_welfare_services_negated_iff`, `art10_public_welfare_services_edges` |

**Outside this module.** The assessment of eligible entities, public welfare activities and state encouragement/support — all determined by external norms or facts.

**Scope note.** Article 10 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Social.FamilyEducation.PublicWelfareServicesPromotion.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_06_028/articles/第010条.md`; national coverage entries are in [`data/semantic_coverage/family-education-public-welfare.json`](../../../../data/semantic_coverage/family-education-public-welfare.json).
