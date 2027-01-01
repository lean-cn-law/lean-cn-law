# Leadership and coordination mechanism for black soil protection: Black Soil Protection Law Art. 6

[中文](../../../topics/ecology/black-soil-governance-system.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean) · [Mapping shard](../../mapping/ecology/black-soil-governance-system.md)

Article 6 has three paragraphs covering State Council and four provincial governments' leadership/responsibility, coordination mechanisms by county-level and above local governments, and township assistance/promotion/supervision.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on leadership/coordination, implementation of responsibilities, promotion and supervision.

## Boundary checked by the model

- **Art. 6 para. 1**: strengthen leadership, organization, coordination, supervision and overall policy ∧ four provincial governments responsible for black soil quantity, quality and ecological environment.
- **Art. 6 para. 2**: establish coordination mechanism ∧ strengthen coordination guidance ∧ clarify responsibilities ∧ promote implementation.
- **Art. 6 para. 3**: township governments assist organization/implementation ∧ promote suitable measures ∧ urge fulfilment of obligations.

## Examples and boundaries

- Each paragraph holds where all listed items hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Scope of the four provincial regions in para. 1**: specific areas in Heilongjiang, Jilin, Liaoning and Inner Mongolia and boundaries of responsibility.
2. **"Other relevant departments" in para. 2**: membership of the coordination mechanism and lead department.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.GovernanceSystem`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/GovernanceSystem.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
