## Notary Law Art. 47: commencement date

The Notary Law of the PRC (`cn_04_047`, amended 2017-09-01, effective 2018-01-01), Article 47: this Law shall take effect on March 1, 2006.

Module `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`, namespace `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`. Distinct from the existing `LawyersAndNotarization` / `Notarization` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 47 (commencement) | This Law takes effect on March 1, 2006 → Article 47 satisfied. | `art47_notarization_commencement_iff`, `art47_notarization_commencement_negated_iff`, `art47_notarization_commencement_edges` |

**Outside this module.** The assessment of effect of the commencement date — all determined by external norms or facts.

**Scope note.** Article 47 is a single-element requirement. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; killed 2/2, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_047/articles/第047条.md`; national coverage entries are in [`data/semantic_coverage/notarization-commencement.json`](../../../../data/semantic_coverage/notarization-commencement.json).
