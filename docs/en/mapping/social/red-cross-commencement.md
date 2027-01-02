## Red Cross Law Art. 30: Effective Date

Article 30 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that this Law takes effect on 8 May 2017.

Module `CnLaw.Semantics.Social.RedCrossSociety.Commencement`, namespace `CnLaw.Semantics.Social.RedCrossSociety.Commencement`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 (effective date) | Effective date is valid and is 8 May 2017 (exact `Ymd` check `valid ∧ year=2017 ∧ month=5 ∧ day=8`) ∧ this Law takes effect on that date → Art. 30 holds. | `art30_commencement_iff`, `art30_commencement_negated_iff`, `art30_commencement_edges` |

**Not included.** Specific effects of commencement beyond the date are left to external facts or authoritative interpretation. Boundary examples cover 2017-05-08, 2017-05-09, 2017-05-07 and 2018-05-08.

**Usage note.** Art. 30 is the conjunction of the exact date and the fact of taking effect. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Commencement.lean --check-downstream` (15 candidates: 15 valid, 0 invalid; 15/15 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-commencement.json`](../../../../data/semantic_coverage/red-cross-commencement.json).
