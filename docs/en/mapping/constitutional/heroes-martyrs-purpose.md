## Heroes and Martyrs Protection Law Art. 1: Purpose

Article 1 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) states five purposes: strengthening protection of heroes and martyrs, safeguarding public interests, inheriting and promoting their spirit and patriotism, cultivating core socialist values, and stimulating spiritual strength for the Chinese Dream.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (five purposes) | Strengthen protection ∧ safeguard public interest ∧ inherit/promote spirit ∧ cultivate values ∧ stimulate spiritual strength → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Specific findings on the five purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of five purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; 17/17 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-purpose.json`](../../../../data/semantic_coverage/heroes-martyrs-purpose.json).
