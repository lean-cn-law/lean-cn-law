# Harmless treatment and resource utilization of livestock manure: Black Soil Protection Law Art. 19

[中文](../../../topics/ecology/black-soil-livestock-manure.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/LivestockManure.lean) · [Mapping shard](../../mapping/ecology/black-soil-livestock-manure.md)

Article 19 has two paragraphs covering livestock manure treatment obligations of breeding entities/individuals and support duties of county-level and above governments.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on harmless treatment, resource utilization and field-return focus.

## Boundary checked by the model

- **Art. 19 para. 1**: harmless treatment ∧ resource utilization ∧ focus on local/nearby return to fields ∧ promote green circular planting-breeding agriculture.
- **Art. 19 para. 2**: county-level and above government supports harmless treatment ∧ supports resource utilization.

## Examples and boundaries

- Para. 1 holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Scientifically carry out" in para. 1**: technical standards and determination for manure treatment.
2. **"Focus on local/nearby return to fields" in para. 1**: return ratio requirements and transport radius.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.LivestockManure`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LivestockManure.lean --check-downstream`: 20 candidates (20 valid, 0 invalid), 20/20 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
