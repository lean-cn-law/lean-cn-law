## People's Mediation Law Art. 16: Mediator Lost-Work Allowance, Medical/Living Assistance and Survivor Pension

Article 16 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides for appropriate lost-work allowances for mediators, necessary medical and living assistance from local governments for work-related injury/disability with living difficulties, and survivor pensions for spouses and children of mediators who died in service.

Module `CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 16 first sentence (lost-work allowance) | Mediators given appropriate allowance → requirement holds. | `art16_lost_work_allowance_iff`, `art16_lost_work_allowance_negated_iff`, `art16_lost_work_allowance_edges` |
| Art. 16 second sentence (medical/living assistance) | Not in injury/disability difficulty case ∨ local government provides necessary assistance → requirement holds. | `art16_medical_living_assistance_iff`, `art16_medical_living_assistance_negated_iff`, `art16_medical_living_assistance_edges` |
| Art. 16 third sentence (survivor pension) | Spouses/children of mediators who died in service enjoy pension per State regulations → requirement holds. | `art16_survivor_pension_iff`, `art16_survivor_pension_negated_iff`, `art16_survivor_pension_edges` |

**Not included.** Specific findings on mediators, injury/disability difficulty, assistance and pension are left to external facts or authoritative interpretation.

**Usage note.** The sentences are modeled separately, sharing the complete Article 16 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediatorSubsidiesAndAssistance.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第016条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-mediator-subsidies-assistance.json`](../../../../data/semantic_coverage/people-mediation-mediator-subsidies-assistance.json).
