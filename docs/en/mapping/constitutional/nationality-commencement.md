## Nationality Law Art. 18: commencement and promulgation

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 18: this Law takes effect on the date of its promulgation.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 18 (commencement) | This Law takes effect on the date of promulgation → Article 18 satisfied. | `art18_nationality_commencement_iff`, `art18_nationality_commencement_negated_iff`, `art18_nationality_commencement_edges` |

**Outside this module.** The assessment of promulgation and commencement date — all determined by external norms or facts.

**Scope note.** Article 18 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityCommencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/nationality-commencement.json`](../../../../data/semantic_coverage/nationality-commencement.json).
