## Heroes and Martyrs Protection Law Art. 30: Commencement

Article 30 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides that the Law takes effect on 1 May 2018.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 (commencement) | Effective date is 2018-05-01 ∧ Law takes effect on 2018-05-01 → Art. 30 holds. | `art30_commencement_iff`, `art30_commencement_negated_iff`, `art30_commencement_edges` |

**Not included.** Specific findings on effective date and taking effect are left to external facts or authoritative interpretation; the effective date follows the text and source data `effective` field (2018-05-01).

**Usage note.** Uses `CnLaw.Kernel.TimePeriod.Ymd` exact Gregorian dates; invalid dates fail closed. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-commencement.json`](../../../../data/semantic_coverage/heroes-martyrs-commencement.json).
