## Assembly Law Art. 36: Effective Date

Article 36 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that this Law takes effect on the date of promulgation.

Module `CnLaw.Semantics.Constitutional.Assembly.Commencement`, namespace `CnLaw.Semantics.Constitutional.Assembly.Commencement`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 (effective date) | This Law takes effect on the date of promulgation → Art. 36 holds. | `art36_commencement_iff`, `art36_commencement_negated_iff`, `art36_commencement_edges` |

**Not included.** Determining the date of promulgation and the effective date is left to external facts or authoritative interpretation.

**Usage note.** Art. 36 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/Commencement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第036条.md`; national coverage registration is in [`data/semantic_coverage/assembly-commencement.json`](../../../../data/semantic_coverage/assembly-commencement.json).
