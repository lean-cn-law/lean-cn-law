# Support for Red Cross public welfare undertakings: Red Cross Law Art. 18

[中文](../../../topics/social/red-cross-public-welfare-support.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean) · [Mapping shard](../../mapping/social/red-cross-public-welfare-support.md)

Article 18 of the Red Cross Law provides that the State supports public welfare undertakings run by the Red Cross that are consistent with its purposes.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific findings on public welfare undertakings, consistency and State support.

## Boundary checked by the model

- **Art. 18**: Red Cross runs public welfare undertakings consistent with its purposes ∧ State gives support.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Public welfare undertakings consistent with its purposes"**: scope and test.
2. **"Support"**: tax, premises, funding and other forms.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 18 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PublicWelfareSupport.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
