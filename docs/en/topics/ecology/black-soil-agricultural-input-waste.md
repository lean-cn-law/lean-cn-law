# Recovery and utilization of agricultural input packaging and waste: Black Soil Protection Law Art. 18

[中文](../../../topics/ecology/black-soil-agricultural-input-waste.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean) · [Mapping shard](../../mapping/ecology/black-soil-agricultural-input-waste.md)

Article 18 has two paragraphs covering recovery and utilization obligations of agricultural input producers, operators and users, and county government support duties.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on recovery, utilization/treatment and pollution prevention.

## Boundary checked by the model

- **Art. 18 para. 1**: lawful recovery ∧ resource utilization or harmless treatment ∧ no arbitrary discarding ∧ prevention of black soil pollution.
- **Art. 18 para. 2**: county government takes measures ∧ supports recovery and utilization/treatment of agricultural input packaging and waste.

## Examples and boundaries

- Para. 1 holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **Allocation of liability in para. 1**: division of recovery duties among producers, operators and users.
2. **Support measures in para. 2**: types such as fiscal subsidies and collection network construction.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.AgriculturalInputWaste`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/AgriculturalInputWaste.lean --check-downstream`: 20 candidates (20 valid, 0 invalid), 20/20 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
