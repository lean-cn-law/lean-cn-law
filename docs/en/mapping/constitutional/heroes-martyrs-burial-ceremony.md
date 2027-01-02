## Heroes and Martyrs Protection Law Art. 11: Welcome and Burial Ceremony for Heroes and Martyrs

Article 11 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires county-level and above governments and military departments to hold solemn, sober, civilised and frugal welcome and burial ceremonies when burying heroes and martyrs.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11 (burial ceremony) | Hold welcome/burial ceremony ∧ ceremony solemn/sober/civilised/frugal → Art. 11 holds. | `art11_burial_ceremony_iff`, `art11_burial_ceremony_negated_iff`, `art11_burial_ceremony_edges` |

**Not included.** Specific findings on ceremony holders, ceremony and its qualities are left to external facts or authoritative interpretation.

**Usage note.** Art. 11 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.BurialCeremony`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/BurialCeremony.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-burial-ceremony.json`](../../../../data/semantic_coverage/heroes-martyrs-burial-ceremony.json).
