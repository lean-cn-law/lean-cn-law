# Support, safeguard and supervision by governments: Red Cross Law Art. 5

[中文](../../../topics/social/red-cross-government-support.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean) · [Mapping shard](../../mapping/social/red-cross-government-support.md)

Article 5 of the Red Cross Law provides that people's governments at all levels support and fund the Red Cross, safeguard its lawful performance of duties, and supervise its activities.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific performance and findings on support/funding, safeguarding and supervision.

## Boundary checked by the model

- **Art. 5**: support and fund ∧ safeguard lawful performance of duties ∧ supervise activities.

## Examples and boundaries

- Holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Funding"**: budget and subsidy forms.
2. **"Supervise its activities"**: supervising bodies, methods and limits.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.GovernmentSupportAndSupervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/GovernmentSupportAndSupervision.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
