## Foreign-Related Civil Relations Law Art. 52: Effective Date

Article 52 of the PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, adopted 2010-10-28, effective 2011-04-01) provides that this Law takes effect on 1 April 2011.

Module `CnLaw.Semantics.Procedural.ForeignRelated.Commencement`, namespace `CnLaw.Semantics.Procedural.ForeignRelated.Commencement`. It does not duplicate the existing `GeneralProvisions` or other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 52 (effective date) | Effective date is valid and is 1 April 2011 (exact `Ymd` check `valid ∧ year=2011 ∧ month=4 ∧ day=1`) ∧ this Law takes effect on that date → Art. 52 holds. | `art52_commencement_iff`, `art52_commencement_negated_iff`, `art52_commencement_edges` |

**Not included.** Specific effects of commencement beyond the date are left to external facts or authoritative interpretation. Boundary examples cover 2011-04-01, 2011-04-02, 2011-04-31 (invalid date) and 2012-04-01.

**Usage note.** Art. 52 is the conjunction of the exact date and the fact of taking effect. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.ForeignRelated.Commencement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Commencement.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_022/articles/第052条.md`; national coverage registration is in [`data/semantic_coverage/foreign-related-civil-law-commencement.json`](../../../../data/semantic_coverage/foreign-related-civil-law-commencement.json).
