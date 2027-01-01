## People's Mediation Law Art. 7: Mass-Organisation Nature of People's Mediation Committees

Article 7 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that people's mediation committees are mass organisations lawfully established to mediate civil disputes.

Module `CnLaw.Semantics.Procedural.PeopleMediation.Nature`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.Nature`. The existing `CnLaw.Semantics.PeopleMediation.Organization` models Art. 7 through organisation category and action vocabulary; this module models the three `FactStatus` elements and completes national coverage registration without duplicating that organisation-type model. Uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 (mass-organisation nature) | Lawfully established ∧ mediates civil disputes ∧ mass organisation → Art. 7 holds. | `art7_nature_iff`, `art7_nature_negated_iff`, `art7_nature_edges` |

**Not included.** Specific findings on lawful establishment, mediation of civil disputes and mass organisation are left to external facts or authoritative interpretation.

**Usage note.** Art. 7 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Nature`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Nature.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-nature.json`](../../../../data/semantic_coverage/people-mediation-nature.json).
