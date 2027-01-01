## Heroes and Martyrs Protection Law Art. 2: Reverence/Remembrance and Historical Merit

Article 2 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides that the State and people revere and remember the sacrifices and contributions of heroes and martyrs, and that heroes and martyrs who devoted themselves to national independence, liberation, prosperity, happiness, world peace and human progress have merits shining in history and an enduring spirit.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2(1) (reverence) | State and people revere/remember sacrifices → paragraph 1 holds. | `art2_reverence_iff`, `art2_reverence_negated_iff`, `art2_reverence_edges` |
| Art. 2(2) (historical merit) | Within defined heroes/martyrs ∧ merits shine/spirit enduring → paragraph 2 holds. | `art2_historical_merit_iff`, `art2_historical_merit_negated_iff`, `art2_historical_merit_edges` |

**Not included.** Specific findings on reverence/remembrance, scope of heroes/martyrs and enduring merits/spirit are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.ReverenceAndHistoricalMemory`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/ReverenceAndHistoricalMemory.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; 8/8 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-reverence-memory.json`](../../../../data/semantic_coverage/heroes-martyrs-reverence-memory.json).
