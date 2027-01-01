## People's Mediation Law Art. 5: Guidance by Judicial Administration Departments and Professional Guidance by Basic-Level People's Courts

Article 5 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that the State Council judicial administration department guides people's mediation work nationwide, county-level and above local people's government judicial administration departments guide work within their administrative regions, and basic-level people's courts give professional guidance on mediation of civil disputes.

Module `CnLaw.Semantics.Procedural.PeopleMediation.Guidance`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.Guidance`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 5(1) first sentence (State Council judicial administration) | Guides national work → requirement holds. | `art5_national_guidance_iff`, `art5_national_guidance_negated_iff`, `art5_national_guidance_edges` |
| Art. 5(1) second sentence (local judicial administration) | County-level and above local judicial administration guides local work → requirement holds. | `art5_local_guidance_iff`, `art5_local_guidance_negated_iff`, `art5_local_guidance_edges` |
| Art. 5(2) (basic-level court professional guidance) | Basic-level court gives professional guidance → requirement holds. | `art5_basic_court_guidance_iff`, `art5_basic_court_guidance_negated_iff`, `art5_basic_court_guidance_edges` |

**Not included.** Specific findings on duties of guiding bodies and content of professional guidance are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Guidance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Guidance.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第005条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-guidance.json`](../../../../data/semantic_coverage/people-mediation-guidance.json).
