## People's Mediation Law Art. 6: State Encouragement and Support, Local Funding Guarantee and Commendation

Article 6 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that the State encourages and supports people's mediation work, county-level and above local governments give necessary support and guarantee for required funding, and commend and reward outstanding committees and mediators under State regulations.

Module `CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6 first sentence (encouragement) | State encourages and supports people's mediation work → requirement holds. | `art6_state_encouragement_iff`, `art6_state_encouragement_negated_iff`, `art6_state_encouragement_edges` |
| Art. 6 second sentence first part (funding) | County-level and above local governments support and guarantee required funding → requirement holds. | `art6_funding_support_iff`, `art6_funding_support_negated_iff`, `art6_funding_support_edges` |
| Art. 6 second sentence second part (commendation) | Commend and reward outstanding committees and mediators per State regulations → requirement holds. | `art6_commendation_iff`, `art6_commendation_negated_iff`, `art6_commendation_edges` |

**Not included.** Specific findings on encouragement, funding support and commendation are left to external facts or authoritative interpretation.

**Usage note.** The sentences and parts are modeled separately, sharing the complete Article 6 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.StateSupportAndFunding`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/StateSupportAndFunding.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-state-support-funding.json`](../../../../data/semantic_coverage/people-mediation-state-support-funding.json).
