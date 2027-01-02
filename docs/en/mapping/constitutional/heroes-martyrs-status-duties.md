## Heroes and Martyrs Protection Law Art. 3: Status of Deeds/Spirit, State Duties and Societal Reverence

Article 3 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides that the deeds and spirit of heroes and martyrs are common historical memory and an important embodiment of core socialist values; the State protects, commends, commemorates, publicises, educates and safeguards dignity/rights; and the whole society respects, learns from and defends heroes and martyrs.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 3(1) (memory and values) | Common historical memory ∧ important embodiment of core values → paragraph 1 holds. | `art3_status_iff`, `art3_status_negated_iff`, `art3_status_edges` |
| Art. 3(2) (state duties) | Protect ∧ commend/commemorate ∧ publicise/educate ∧ safeguard dignity/rights → paragraph 2 holds. | `art3_state_duties_iff`, `art3_state_duties_negated_iff`, `art3_state_duties_edges` |
| Art. 3(3) (societal reverence) | Respect ∧ learn ∧ defend → paragraph 3 holds. | `art3_societal_reverence_iff`, `art3_societal_reverence_negated_iff`, `art3_societal_reverence_edges` |

**Not included.** Specific findings on historical memory, core-values embodiment, state duties and societal reverence are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第003条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-status-duties.json`](../../../../data/semantic_coverage/heroes-martyrs-status-duties.json).
