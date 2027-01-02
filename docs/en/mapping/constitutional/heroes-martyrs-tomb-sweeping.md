## Heroes and Martyrs Protection Law Art. 12: Tomb-Sweeping System/Etiquette and Convenience for Survivors

Article 12 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides that the State establishes and improves the tomb-sweeping system and etiquette norms, guides citizens to sweep solemnly and orderly, and county-level and above departments facilitate tomb sweeping by survivors.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 12(1) (system and etiquette) | Establish/improve system/norms ∧ guide solemn/orderly sweeping → paragraph 1 holds. | `art12_tomb_sweeping_system_iff`, `art12_tomb_sweeping_system_negated_iff`, `art12_tomb_sweeping_system_edges` |
| Art. 12(2) (survivor convenience) | County-level and above departments facilitate survivor sweeping → paragraph 2 holds. | `art12_survivor_convenience_iff`, `art12_survivor_convenience_negated_iff`, `art12_survivor_convenience_edges` |

**Not included.** Specific findings on tomb-sweeping system/etiquette, guidance and convenience are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; 8/8 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第012条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-tomb-sweeping.json`](../../../../data/semantic_coverage/heroes-martyrs-tomb-sweeping.json).
