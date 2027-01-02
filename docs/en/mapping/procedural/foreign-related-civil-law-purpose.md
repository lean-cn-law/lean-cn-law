## Foreign-Related Civil Relations Law Art. 1: Legislative Purpose

Article 1 of the PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, adopted 2010-10-28, effective 2011-04-01) provides that this Law is enacted to clarify the law applicable to foreign-related civil relations, reasonably resolve foreign-related civil disputes, and safeguard the lawful rights and interests of the parties.

Module `CnLaw.Semantics.Procedural.ForeignRelated.Purpose`, namespace `CnLaw.Semantics.Procedural.ForeignRelated.Purpose`. The existing `GeneralProvisions` module covers Arts. 2–10 and 51, not Art. 1; this module does not duplicate it.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (legislative purpose) | Clarify the law applicable to foreign-related civil relations ∧ reasonably resolve foreign-related civil disputes ∧ safeguard the lawful rights and interests of the parties → the Art. 1 requirement holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Realisation and specific findings on the three purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of three purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.ForeignRelated.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/ForeignRelated/Purpose.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_022/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/foreign-related-civil-law-purpose.json`](../../../../data/semantic_coverage/foreign-related-civil-law-purpose.json).
