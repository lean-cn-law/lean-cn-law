## People's Mediation Law Art. 22: Mediation Methods, Hearing Statements, Explanation/Guidance and Proposing Solutions

Article 22 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that mediators adopt multiple methods according to the dispute, fully hear parties' statements, explain relevant laws, regulations and State policies, patiently guide, propose solutions on equal consultation and mutual accommodation, and help parties voluntarily reach mediation agreements.

Module `CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22 (six requirements) | Multiple methods ∧ hear statements ∧ explain laws/policies ∧ patient guidance ∧ propose solution ∧ help voluntary agreement → Art. 22 holds. | `art22_mediation_methods_and_guidance_iff`, `art22_mediation_methods_and_guidance_negated_iff`, `art22_mediation_methods_and_guidance_edges` |

**Not included.** Specific findings on methods, hearing, explanation/guidance and proposed solutions are left to external facts or authoritative interpretation; "may adopt multiple methods" is discretionary and input as actual method adopted.

**Usage note.** Art. 22 is a conjunction of six requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationMethodsAndGuidance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationMethodsAndGuidance.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-methods-guidance.json`](../../../../data/semantic_coverage/people-mediation-methods-guidance.json).
