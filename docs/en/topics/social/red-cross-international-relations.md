# International friendly cooperation: Red Cross Law Art. 6

[中文](../../../topics/social/red-cross-international-relations.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/InternationalRelations.lean) · [Mapping shard](../../mapping/social/red-cross-international-relations.md)

Article 6 of the Red Cross Law provides that the Red Cross Society of China develops friendly cooperative relations with Red Cross and Red Crescent societies of all countries on the principles of independence, equality and mutual respect.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific findings on the principles and development of friendly cooperation.

## Boundary checked by the model

- **Art. 6**: follows independence, equality and mutual respect ∧ develops friendly cooperation with national Red Cross and Red Crescent societies.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Independence, equality and mutual respect"**: content of the principles.
2. **"Friendly cooperative relations"**: authority and procedure for external relations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/InternationalRelations.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
