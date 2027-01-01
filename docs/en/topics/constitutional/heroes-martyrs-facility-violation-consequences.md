# Five legal consequences of encroaching on, destroying or defacing memorial facilities: Heroes and Martyrs Protection Law Art. 28

[中文](../../../topics/constitutional/heroes-martyrs-facility-violation-consequences.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-facility-violation-consequences.md)

Article 28 of the Law provides for correction order, civil liability, cultural relic law penalty, public security penalty and criminal liability.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on elements and application of the five consequences.

## Boundary checked by the model

- **Correction order**: county-level or above competent department.
- **Civil liability**: borne per law where loss caused.
- **Cultural relic law penalty**: per Cultural Relics Protection Law where protected unit.
- **Public security penalty**: by public security organ where violation of public security management.
- **Criminal liability**: pursued per law where crime constituted.

## Examples and boundaries

- Each model is conditional: holds when condition negated or consequence holds; negated when condition holds without consequence; undetermined when condition undetermined and no consequence.

## Questions for legal review

1. **"Encroach, destroy, deface"**: conduct types and extent.
2. **"Protected cultural relic unit"**: designation criteria.
3. **"Violation of public security management"**: interface with Public Security Administration Punishments Law.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilityViolationConsequences.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
