## People's Mediation Law Art. 11: Mediation Work Systems, Listening to Public Opinion and Accepting Public Supervision

Article 11 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) requires people's mediation committees to establish and improve mediation work systems, listen to public opinion and accept public supervision.

Module `CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11 (work systems and supervision) | Establish/improve systems ∧ listen to public opinion ∧ accept public supervision → Art. 11 holds. | `art11_work_systems_and_supervision_iff`, `art11_work_systems_and_supervision_negated_iff`, `art11_work_systems_and_supervision_edges` |

**Not included.** Specific findings on work systems, listening and supervision are left to external facts or authoritative interpretation.

**Usage note.** Art. 11 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.WorkSystemsAndSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/WorkSystemsAndSupervision.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-work-systems-supervision.json`](../../../../data/semantic_coverage/people-mediation-work-systems-supervision.json).
