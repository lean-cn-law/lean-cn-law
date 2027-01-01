# Black soil protection policy and objectives: Black Soil Protection Law Art. 3

[中文](../../../topics/ecology/black-soil-policy-objectives.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/PolicyAndObjectives.lean) · [Mapping shard](../../mapping/ecology/black-soil-policy-objectives.md)

Article 3 provides for national black soil protection policy, fiscal investment, four comprehensive measure types, and objectives on total quantity, functions, quality and production capacity.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on policy, investment, measures and objective achievement.

## Boundary checked by the model

- **Art. 3**: scientific and effective policy ∧ guaranteed fiscal investment ∧ comprehensive engineering, agronomic, agricultural machinery and biological measures ∧ protection of production capacity ∧ no decrease in total quantity ∧ no functional degradation ∧ quality improvement ∧ sustainable capacity.

## Examples and boundaries

- Holds where all eight requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Scientific and effective"**: assessment criteria and assessing authority.
2. **Four indicators (quantity, function, quality, capacity)**: monitoring cycle, statistical basis and assessment alignment.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.PolicyAndObjectives`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/PolicyAndObjectives.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
