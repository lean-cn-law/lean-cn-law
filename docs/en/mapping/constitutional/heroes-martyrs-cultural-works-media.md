## Heroes and Martyrs Protection Law Art. 18: Culture, Press/Publication, Broadcasting, Film and Cyberspace Departments Encouraging Heroes/Martyrs-Themed Works

Article 18 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires culture, press/publication, radio/TV, film and cyberspace departments to encourage and support the creation, production and promotion of outstanding literary/artistic works, programmes and publications themed on heroes and martyrs and promoting their spirit.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18 (cultural works support) | Departments encourage creation/production/promotion of heroes/martyrs-themed works → Art. 18 holds. | `art18_cultural_works_support_iff`, `art18_cultural_works_support_negated_iff`, `art18_cultural_works_support_edges` |

**Not included.** Specific findings on departments, heroes/martyrs-themed works and encouragement are left to external facts or authoritative interpretation.

**Usage note.** Art. 18 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/CulturalWorksAndMediaSupport.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-cultural-works-media.json`](../../../../data/semantic_coverage/heroes-martyrs-cultural-works-media.json).
