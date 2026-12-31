## Law of Lawyers Art. 7: foreign-related legal services

The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01), Article 7: the State actively develops the foreign-related legal services industry, strengthens the cultivation of foreign-related lawyers, supports law firms in improving foreign-related legal service capacity, encourages the lawyer profession to strengthen international exchange and cooperation, safeguards parties' lawful rights and interests, and serves high-quality development and high-level opening-up.

Module `CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices`, namespace `CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices`. Distinct from the existing `LawyersAndNotarization` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (foreign-related services) | Develop industry ∧ cultivate foreign-related lawyers ∧ support firms' capacity ∧ encourage international exchange ∧ protect parties' rights ∧ serve development/opening-up → Article 7 satisfied. | `art7_foreign_related_legal_services_iff`, `art7_foreign_related_legal_services_negated_iff`, `art7_foreign_related_legal_services_edges` |

**Outside this module.** The assessment of measures and objectives — all determined by external norms or facts.

**Scope note.** Article 7 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_027/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/lawyer-foreign-related-services.json`](../../../../data/semantic_coverage/lawyer-foreign-related-services.json).
