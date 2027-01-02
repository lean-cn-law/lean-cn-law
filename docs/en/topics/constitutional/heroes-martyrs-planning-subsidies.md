# Planning/protection of memorial facilities, cultural relic unit designation and central finance subsidies: Heroes and Martyrs Protection Law Art. 8

[中文](../../../topics/constitutional/heroes-martyrs-planning-subsidies.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-planning-subsidies.md)

Article 8 of the Law provides for planning/protection, relic-unit designation and central finance subsidies for four area types.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on plans, protection/management, relic designation and subsidies.

## Boundary checked by the model

- **Paragraph 1**: included in plans ∧ strengthen protection/management ∧ significant facilities designated as relic protection units per Law.
- **Paragraph 2**: not in four area types ∨ central finance subsidises repair/protection per State regulations.

## Examples and boundaries

- Paragraph 1 is a conjunction of three; paragraph 2 conditional: holds where condition negated or subsidised; negated where condition holds without subsidy; undetermined where condition undetermined and no subsidy.

## Questions for legal review

1. **"Important memorial/educational significance"**: designation criteria.
2. **"Old revolutionary, ethnic, border, poverty areas"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 8 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilitiesPlanningAndSubsidies`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MemorialFacilitiesPlanningAndSubsidies.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
