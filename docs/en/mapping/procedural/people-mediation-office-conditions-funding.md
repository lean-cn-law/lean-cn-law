## People's Mediation Law Art. 12: Office Conditions and Work Funding Provided by Villagers'/Residents' Committees and Enterprises/Institutions

Article 12 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) requires villagers' committees, residents' committees and enterprises and institutions to provide office conditions and necessary work funding for people's mediation committees.

Module `CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 12 (office conditions and funding) | Provide office conditions ∧ provide necessary work funding → Art. 12 holds. | `art12_office_conditions_and_funding_iff`, `art12_office_conditions_and_funding_negated_iff`, `art12_office_conditions_and_funding_edges` |

**Not included.** Specific findings on providers, office conditions and necessary funding are left to external facts or authoritative interpretation.

**Usage note.** Art. 12 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.OfficeConditionsAndFunding`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OfficeConditionsAndFunding.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第012条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-office-conditions-funding.json`](../../../../data/semantic_coverage/people-mediation-office-conditions-funding.json).
