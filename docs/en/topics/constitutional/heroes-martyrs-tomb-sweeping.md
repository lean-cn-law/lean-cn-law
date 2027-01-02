# Tomb-sweeping system/etiquette and convenience for survivors: Heroes and Martyrs Protection Law Art. 12

[中文](../../../topics/constitutional/heroes-martyrs-tomb-sweeping.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-tomb-sweeping.md)

Article 12 of the Law provides for tomb-sweeping system/etiquette, guidance and convenience for survivors.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on system/etiquette, guidance and convenience.

## Boundary checked by the model

- **Paragraph 1**: establish/improve system/etiquette ∧ guide solemn/orderly sweeping.
- **Paragraph 2**: county-level and above departments facilitate survivor sweeping.

## Examples and boundaries

- Paragraph 1 is a conjunction of two; paragraph 2 single requirement; three-valued propagation.

## Questions for legal review

1. **"Tomb-sweeping system and etiquette norms"**: national-level content.
2. **"Survivors of heroes and martyrs"**: scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 12 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.TombSweepingSystem`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/TombSweepingSystem.lean --check-downstream`: 8 candidates (8 valid, 0 invalid), 8/8 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
