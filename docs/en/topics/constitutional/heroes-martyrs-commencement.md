# Commencement: Heroes and Martyrs Protection Law Art. 30

[中文](../../../topics/constitutional/heroes-martyrs-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean) · [Mapping shard](../../mapping/constitutional/heroes-martyrs-commencement.md)

Article 30 of the Law provides that the Law takes effect on 1 May 2018.

## Source and scope

- PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01).
- Does not duplicate existing `HeroesMartyrs` modules.
- Not included: specific findings on effective date and taking effect.

## Boundary checked by the model

- **Art. 30**: effective date is 2018-05-01 ∧ Law takes effect on 2018-05-01.

## Examples and boundaries

- Holds where date is 2018-05-01 and taking-effect fact holds; 2018-04-30, 2018-05-02, 2019-05-01, 2018-04-27 negated; invalid dates fail closed.

## Questions for legal review

1. **"Effective from 1 May 2018"**: whether the date is included.
2. Relation between promulgation date (2018-04-27) and effective date.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
