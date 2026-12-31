## Law of Lawyers Art. 65: commencement date

The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01), Article 65: this Law shall take effect on June 1, 2008.

Module `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement`, namespace `CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement`. Distinct from the existing `LawyersAndNotarization` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 65 (commencement) | This Law takes effect on June 1, 2008 → Article 65 satisfied. | `art65_lawyer_commencement_iff`, `art65_lawyer_commencement_negated_iff`, `art65_lawyer_commencement_edges` |

**Outside this module.** The assessment of effect of the commencement date — all determined by external norms or facts.

**Scope note.** Article 65 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerCommencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_027/articles/第065条.md`; national coverage entries are in [`data/semantic_coverage/lawyer-commencement.json`](../../../../data/semantic_coverage/lawyer-commencement.json).
