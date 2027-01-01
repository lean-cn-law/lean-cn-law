# Culture, press/publication, broadcasting, film and cyberspace departments encouraging heroes/martyrs-themed works: Heroes and Martyrs Protection Law Art. 18

[中文](../../../topics/constitutional/heroes-martyrs-cultural-works-media.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/CulturalWorksAndMediaSupport.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-cultural-works-media.md)

Article 18 of the Law requires relevant departments to encourage the creation/production/promotion of outstanding heroes/martyrs-themed works.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on departments, themed works and encouragement.

## Boundary checked by the model

- **Art. 18**: culture, press/publication, radio/TV, film and cyberspace departments encourage creation/production/promotion of outstanding heroes/martyrs-themed works.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Outstanding literary/artistic works"**: criterion.
2. **"Promotion"**: scope of support measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/CulturalWorksAndMediaSupport.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
