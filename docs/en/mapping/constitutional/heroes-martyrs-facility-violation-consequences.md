## Heroes and Martyrs Protection Law Art. 28: Five Legal Consequences of Encroaching on, Destroying or Defacing Memorial Facilities

Article 28 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides five consequences for encroaching on, destroying or defacing heroes/martyrs memorial facilities: correction order, civil liability, cultural relic law penalty, public security penalty and criminal liability.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 (correction order) | No encroachment/destruction/defacement ∨ competent department orders correction → requirement holds. | `art28_correction_order_iff`, `art28_correction_order_negated_iff`, `art28_correction_order_edges` |
| Art. 28 (civil liability) | No loss caused ∨ bears civil liability per law → requirement holds. | `art28_civil_liability_iff`, `art28_civil_liability_negated_iff`, `art28_civil_liability_edges` |
| Art. 28 (cultural relic law penalty) | Not a protected cultural relic unit ∨ penalised per Cultural Relics Protection Law → requirement holds. | `art28_cultural_relics_penalty_iff`, `art28_cultural_relics_penalty_negated_iff`, `art28_cultural_relics_penalty_edges` |
| Art. 28 (public security penalty) | No violation of public security management ∨ public security organ penalises per law → requirement holds. | `art28_public_security_penalty_iff`, `art28_public_security_penalty_negated_iff`, `art28_public_security_penalty_edges` |
| Art. 28 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → requirement holds. | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |

**Not included.** Specific findings on elements and application of the five consequences are left to external facts or authoritative interpretation.

**Usage note.** Modeled as separate conditionals sharing the complete Article 28 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-facility-violation-consequences.json`](../../../../data/semantic_coverage/heroes-martyrs-facility-violation-consequences.json).
