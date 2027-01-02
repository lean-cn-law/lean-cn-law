# Wide publicity by radio/TV, press/publication and internet information service providers: Heroes and Martyrs Protection Law Art. 19

[中文](../../../topics/constitutional/heroes-martyrs-media-publicity.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-media-publicity.md)

Article 19 of the Law requires media and internet providers to widely publicise deeds and spirit through listed methods.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on methods and wide publicity.

## Boundary checked by the model

- **Art. 19**: use listed methods ∧ widely publicise deeds and spirit.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Widely publicise"**: extent and assessment.
2. **"And other methods"**: open-ended enumeration.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
