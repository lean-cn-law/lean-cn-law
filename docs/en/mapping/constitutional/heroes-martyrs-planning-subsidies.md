## Heroes and Martyrs Protection Law Art. 8: Planning/Protection of Memorial Facilities, Cultural Relic Unit Designation and Central Finance Subsidies

Article 8 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) requires county-level and above governments to include memorial facility construction/protection in development and urban/rural plans, strengthen protection and management, designate significant facilities as cultural relic protection units per the Cultural Relics Protection Law, and central finance to subsidise repair/protection in old revolutionary, ethnic, border and poverty areas per State regulations.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 8(1) (planning and relic units) | Included in plans ∧ strengthen protection/management ∧ significant facilities designated per Law → paragraph 1 holds. | `art8_planning_iff`, `art8_planning_negated_iff`, `art8_planning_edges` |
| Art. 8(2) (central finance subsidy) | Not in the four area types ∨ central finance subsidises per State regulations → paragraph 2 holds. | `art8_subsidy_iff`, `art8_subsidy_negated_iff`, `art8_subsidy_edges` |

**Not included.** Specific findings on plans, protection/management, relic designation and subsidies in the four area types are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第008条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-planning-subsidies.json`](../../../../data/semantic_coverage/heroes-martyrs-planning-subsidies.json).
