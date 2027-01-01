# Participation of major grain-selling regions and cross-regional investment protection mechanism: Black Soil Protection Law Art. 24

[中文](../../../topics/ecology/black-soil-cross-regional-protection.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean) · [Mapping shard](../../mapping/ecology/black-soil-cross-regional-protection.md)

Article 24 encourages major grain-selling regions to participate in black soil protection through economic cooperation methods and establishes a cross-regional investment protection mechanism.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on major grain-selling regions, the four provincial regions, economic cooperation methods and the cross-regional mechanism.

## Boundary checked by the model

- **Art. 24**: encourage major grain-selling regions to participate through financial support, stable grain purchase/sales relationships with the four provincial regions and other economic cooperation methods ∧ establish/improve cross-regional investment protection mechanism.

## Examples and boundaries

- Holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Major grain-selling regions"**: scope and alignment with the grain security law definition.
2. **"Cross-regional investment protection mechanism"**: funding, benefit compensation and alignment with ecological protection compensation systems.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.CrossRegionalProtection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/CrossRegionalProtection.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
