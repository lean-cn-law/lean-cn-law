# Incentive policy combining use with nurturing and protection-effect orientation: Black Soil Protection Law Art. 23

[中文](../../../topics/ecology/black-soil-incentive-policy.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean) · [Mapping shard](../../mapping/ecology/black-soil-incentive-policy.md)

Article 23 provides that the State implements an incentive policy combining use with nurturing and oriented towards protection effects, and grants rewards and subsidies to agricultural operators adopting protection, governance and restoration measures.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on incentive policy, protection effects, rewards/subsidies and measures.

## Boundary checked by the model

- **Art. 23**: combine use with nurturing ∧ protection-effect orientation ∧ implement incentive policy ∧ grant rewards/subsidies to agricultural operators adopting protection/governance/restoration measures according to State provisions.

## Examples and boundaries

- Holds where all four requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Combining use with nurturing"**: criteria and assessment for combining land use with soil nurturing.
2. **"Protection-effect orientation"**: evaluation method linking rewards/subsidies to protection effects and funding sources.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.IncentivePolicy`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/IncentivePolicy.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
