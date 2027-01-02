## Intangible Cultural Heritage Law Art. 14: Lawful Surveys by Citizens, Legal Persons and Other Organisations

Article 14 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that citizens, legal persons and other organisations may conduct intangible cultural heritage surveys according to law.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 14 (surveys by social actors) | Citizens, legal persons and other organisations conduct survey according to law → Art. 14 holds. | `art14_survey_by_social_actors_iff`, `art14_survey_by_social_actors_negated_iff`, `art14_survey_by_social_actors_edges` |

**Not included.** Specific findings on survey subjects, survey conduct and conformity to law are left to external facts or authoritative interpretation; "may conduct according to law" is discretionary and marked by input facts.

**Usage note.** Art. 14 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.SurveyBySocialActors`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/SurveyBySocialActors.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第014条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-survey-actors.json`](../../../../data/semantic_coverage/intangible-heritage-survey-actors.json).
