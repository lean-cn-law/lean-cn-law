# Purpose: Heroes and Martyrs Protection Law Art. 1

[中文](../../../topics/constitutional/heroes-martyrs-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-purpose.md)

Article 1 of the Heroes and Martyrs Protection Law states five purposes: protection, public interest, spirit, core socialist values and spiritual strength.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on the five purposes.

## Boundary checked by the model

- **Art. 1**: strengthen protection ∧ safeguard public interest ∧ inherit/promote spirit ∧ cultivate values ∧ stimulate spiritual strength.

## Examples and boundaries

- Holds when all five hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Public interest"**: scope.
2. **"Heroes and martyrs spirit, patriotism"**: content.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Purpose.lean --check-downstream`: 17 candidates (17 valid, 0 invalid), 17/17 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
