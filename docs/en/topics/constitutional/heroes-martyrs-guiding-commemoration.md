# Guiding citizens to remember deeds and inherit spirit through various forms: Heroes and Martyrs Protection Law Art. 13

[中文](../../../topics/constitutional/heroes-martyrs-guiding-commemoration.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/GuidingCommemorationActivities.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-guiding-commemoration.md)

Article 13 of the Law provides for guiding citizens through visits, collective oath and online memorials to remember deeds and inherit spirit.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on guiding forms, remembering deeds and inheriting spirit.

## Boundary checked by the model

- **Art. 13**: guide multiple forms ∧ remember deeds ∧ inherit/promote spirit.

## Examples and boundaries

- Holds when all three hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"And other forms"**: whether guiding forms are open-ended.
2. **"Inherit and promote spirit"**: evaluation standard.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 13 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GuidingCommemorationActivities.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
