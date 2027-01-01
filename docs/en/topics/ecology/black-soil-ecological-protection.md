# Black soil ecological protection and surrounding environment restoration: Black Soil Protection Law Art. 15

[中文](../../../topics/ecology/black-soil-ecological-protection.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean) · [Mapping shard](../../mapping/ecology/black-soil-ecological-protection.md)

Article 15 requires people's governments at or above county level to strengthen black soil ecological protection, surrounding forest/grassland/wetland restoration, barren hill/slope governance and ecological function improvement.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on protection/restoration, governance, ecological functions and natural environment.

## Boundary checked by the model

- **Art. 15**: ecological protection and surrounding forest/grassland/wetland restoration ∧ barren hill/slope governance ∧ improved ecological functions (water conservation, soil conservation, windbreak/sand fixation, biodiversity) ∧ maintained natural environment conducive to black soil protection.

## Examples and boundaries

- Holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Surrounding forests, grasslands and wetlands"**: scope and alignment with forest, grassland and wetland protection laws.
2. **"Other ecological functions"**: determination of functions beyond the four listed.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 15 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.EcologicalProtection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EcologicalProtection.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
