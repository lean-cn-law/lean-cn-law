# Legislative purpose: Black Soil Protection Law Art. 1

[中文](../../../topics/ecology/black-soil-legislative-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean) · [Mapping shard](../../mapping/ecology/black-soil-legislative-purpose.md)

Article 1 states the legislative purposes: protecting black soil resources, steadily restoring and improving basic fertility, promoting sustainable resource utilization, maintaining ecological balance, and safeguarding national food security.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on realisation of the five legislative purposes.

## Boundary checked by the model

- **Art. 1**: protect black soil resources ∧ restore/improve basic fertility ∧ sustainable utilization ∧ maintain ecological balance ∧ safeguard national food security.

## Examples and boundaries

- Holds where all five purposes hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Justiciability of the purpose clause**: whether Art. 1 can independently serve as an interpretive or adjudicative basis.
2. **"Safeguard national food security"**: alignment with black soil protection assessment objectives.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.LegislativePurpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/LegislativePurpose.lean --check-downstream`: 17 candidates (17 valid, 0 invalid), 17/17 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
