## Nationality Law Art. 8: effects of joining PRC nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 8: upon approval of an application to join PRC nationality, the applicant acquires PRC nationality; a person approved to join PRC nationality shall not retain foreign nationality.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 8 (effects) | Approved application acquires PRC nationality ∧ approved naturalized person may not retain foreign nationality → Article 8 satisfied. | `art8_naturalization_effects_iff`, `art8_naturalization_effects_negated_iff`, `art8_naturalization_effects_edges` |

**Outside this module.** The assessment of acquisition of nationality and non-retention of foreign nationality — all determined by external norms or facts.

**Scope note.** Article 8 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第008条.md`; national coverage entries are in [`data/semantic_coverage/nationality-naturalization-effects.json`](../../../../data/semantic_coverage/nationality-naturalization-effects.json).
