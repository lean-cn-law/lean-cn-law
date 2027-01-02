## Heroes and Martyrs Protection Law Art. 19: Wide Publicity by Radio/TV, Press/Publication and Internet Information Service Providers

Article 19 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires radio/TV stations, press/publication units and internet information service providers to widely publicise the deeds and spirit of heroes and martyrs through broadcasting/publishing themed works, public service advertisements and columns.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19 (media publicity) | Media/internet providers use listed methods ∧ widely publicise deeds/spirit → Art. 19 holds. | `art19_media_publicity_iff`, `art19_media_publicity_negated_iff`, `art19_media_publicity_edges` |

**Not included.** Specific findings on methods and wide publicity are left to external facts or authoritative interpretation.

**Usage note.** Art. 19 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-media-publicity.json`](../../../../data/semantic_coverage/heroes-martyrs-media-publicity.json).
