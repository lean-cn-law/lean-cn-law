# New agricultural subsidy policy system: Rural Revitalization Promotion Law Art. 60

[中文](../../../topics/economic/rural-revitalization-agricultural-subsidies.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-agricultural-subsidies.md)

Article 60 requires the State to build a new agricultural subsidy policy system oriented towards high-quality green development in accordance with the principles of increasing the total amount, optimizing the existing stock and improving efficiency.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: specific findings on the three principles and the meaning of "high-quality green development" and "new agricultural subsidy policy system".

## Boundary checked by the model

- **Art. 60**: increasing total amount ∧ optimizing existing stock ∧ improving efficiency ∧ building a new agricultural subsidy policy system oriented towards high-quality green development.

## Examples and boundaries

- Holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Increase total amount, optimize existing stock and improve efficiency"**: whether all three are independent principles.
2. **"Oriented towards high-quality green development"**: whether it is an independent element of the new policy system.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 60 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.AgriculturalSubsidies`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/AgriculturalSubsidies.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
