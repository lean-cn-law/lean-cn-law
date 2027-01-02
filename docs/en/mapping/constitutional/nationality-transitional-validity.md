## Nationality Law Art. 17: validity of nationality acquired or lost before promulgation

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 17: where PRC nationality was acquired or lost before the promulgation of this Law, it continues to be valid.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 17 (transitional validity) | Acquired or lost PRC nationality before promulgation ∧ continues to be valid → Article 17 satisfied. | `art17_transitional_validity_iff`, `art17_transitional_validity_negated_iff`, `art17_transitional_validity_edges` |

**Outside this module.** The assessment of pre-promulgation acquisition/loss and continuing validity — all determined by external norms or facts.

**Scope note.** Article 17 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第017条.md`; national coverage entries are in [`data/semantic_coverage/nationality-transitional-validity.json`](../../../../data/semantic_coverage/nationality-transitional-validity.json).
