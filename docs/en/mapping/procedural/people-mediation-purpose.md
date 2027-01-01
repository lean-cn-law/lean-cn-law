## People's Mediation Law Art. 1: Purpose

Article 1 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) states the purposes of improving the people's mediation system, standardising people's mediation activities, timely resolving civil disputes, and maintaining social harmony and stability.

Module `CnLaw.Semantics.Procedural.PeopleMediation.Purpose`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.Purpose`. It does not duplicate existing `PeopleMediation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (four purposes) | Improve system ∧ standardise activities ∧ resolve disputes timely ∧ maintain stability → Art. 1 purpose holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Specific findings on the four purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of four purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Purpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; 13/13 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-purpose.json`](../../../../data/semantic_coverage/people-mediation-purpose.json).
