# Departmental supervision of inputs and funds: Rural Revitalization Promotion Law Art. 72

[中文](../../../topics/economic/rural-revitalization-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-supervision.md)

Article 72 requires development and reform, finance, agriculture and rural affairs, audit and other departments at or above the county level to supervise, according to their respective duties, the priority guarantee mechanism, fund use and performance.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: division of duties among supervisory departments and the specific scope of "performance and other matters".

## Boundary checked by the model

- **Art. 72**: supervision of priority guarantee mechanism implementation ∧ supervision of rural revitalization fund use ∧ supervision of fund performance and other matters.

## Examples and boundaries

- Holds where all three objects are supervised; negated where any is not supervised; undetermined where any is undetermined.

## Questions for legal review

1. **"According to their respective duties"**: how duties are divided and whether overlap exists among supervisory departments.
2. **"Performance and other matters"**: scope and criteria of performance supervision.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 72 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.Supervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Supervision.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
