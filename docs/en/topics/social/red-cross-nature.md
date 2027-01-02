# Nature of the Red Cross Society of China: Red Cross Law Art. 2

[中文](../../../topics/social/red-cross-nature.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/Nature.lean) · [Mapping shard](../../mapping/social/red-cross-nature.md)

Article 2 of the Red Cross Law provides that the Red Cross Society of China is the unified Red Cross organisation of the PRC and a social relief group engaged in humanitarian work.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific findings on both aspects of its nature.

## Boundary checked by the model

- **Art. 2**: unified Red Cross organisation of the PRC ∧ social relief group engaged in humanitarian work.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Unified Red Cross organisation"**: relationship with the State and international Red Cross bodies.
2. **"Social relief group"**: legal person status and registration.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Nature`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Nature.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
