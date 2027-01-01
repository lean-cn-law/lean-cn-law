## Intangible Cultural Heritage Law Art. 9: Encouraging and Supporting Social Participation

Article 9 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides that the State encourages and supports citizens, legal persons and other organisations to participate in intangible cultural heritage protection.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 9 (social participation) | State encourages and supports citizens, legal persons and other organisations to participate → Art. 9 holds. | `art9_participation_encouragement_iff`, `art9_participation_encouragement_negated_iff`, `art9_participation_encouragement_edges` |

**Not included.** Specific findings on encouragement/support measures and participation are left to external facts or authoritative interpretation.

**Usage note.** Art. 9 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ParticipationEncouragement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ParticipationEncouragement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第009条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-participation-encouragement.json`](../../../../data/semantic_coverage/intangible-heritage-participation-encouragement.json).
