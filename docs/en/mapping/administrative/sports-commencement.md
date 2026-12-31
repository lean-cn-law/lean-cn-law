## Sports Law Art. 122: commencement date

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 122: this Law shall take effect on January 1, 2023.

Module `CnLaw.Semantics.Administrative.Sports.Commencement`, namespace `CnLaw.Semantics.Administrative.Sports.Commencement`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 122 (commencement) | This Law takes effect on January 1, 2023 → Article 122 satisfied. | `art122_commencement_iff`, `art122_commencement_negated_iff`, `art122_commencement_edges` |

**Outside this module.** The assessment of effect of the commencement date — all determined by external norms or facts.

**Scope note.** Article 122 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.Commencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第122条.md`; national coverage entries are in [`data/semantic_coverage/sports-commencement.json`](../../../../data/semantic_coverage/sports-commencement.json).
