## People's Mediation Law Art. 31: Legal Binding Force of Mediation Agreements and Performance Supervision

Article 31 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that mediation agreements reached through people's mediation have legal binding force and parties shall perform as agreed, and that people's mediation committees shall supervise performance and urge parties to perform their agreed obligations.

Module `CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 31(1) (binding force) | Agreement has legal binding force ∧ parties perform as agreed → paragraph 1 holds. | `art31_binding_force_iff`, `art31_binding_force_negated_iff`, `art31_binding_force_edges` |
| Art. 31(2) (performance supervision) | Committee supervises performance ∧ urges performance of agreed obligations → paragraph 2 holds. | `art31_supervision_iff`, `art31_supervision_negated_iff`, `art31_supervision_edges` |

**Not included.** Specific findings on legal binding force, performance, supervision and urging performance are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementBindingForceAndSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementBindingForceAndSupervision.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第031条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-binding-force-supervision.json`](../../../../data/semantic_coverage/people-mediation-binding-force-supervision.json).
