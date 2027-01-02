## Foreign State Immunity Law Art. 23: commencement date

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 23: this Law shall take effect on January 1, 2024.

Module `CnLaw.Semantics.Constitutional.Immunity.Commencement`, namespace `CnLaw.Semantics.Constitutional.Immunity.Commencement`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 23 (commencement) | This Law takes effect on January 1, 2024 → Article 23 satisfied. | `art23_commencement_iff`, `art23_commencement_negated_iff`, `art23_commencement_edges` |

**Outside this module.** The assessment of effect of the commencement date — all determined by external norms or facts.

**Scope note.** Article 23 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.Commencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第023条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-commencement.json`](../../../../data/semantic_coverage/foreign-state-immunity-commencement.json).
