## Heroes and Martyrs Protection Law Art. 13: Guiding Citizens to Remember Deeds and Inherit Spirit Through Various Forms

Article 13 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires county-level and above departments to guide citizens, through visiting memorial facilities, collective oath, online memorials and other forms, to remember the deeds of heroes and martyrs and inherit and promote their spirit.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 13 (guiding commemoration) | Guide multiple forms ∧ remember deeds ∧ inherit/promote spirit → Art. 13 holds. | `art13_guiding_commemoration_iff`, `art13_guiding_commemoration_negated_iff`, `art13_guiding_commemoration_edges` |

**Not included.** Specific findings on guiding forms, remembering deeds and inheriting spirit are left to external facts or authoritative interpretation.

**Usage note.** Art. 13 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GuidingCommemorationActivities.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第013条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-guiding-commemoration.json`](../../../../data/semantic_coverage/heroes-martyrs-guiding-commemoration.json).
