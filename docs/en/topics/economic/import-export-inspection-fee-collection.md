# Fees for inspection and inspection/appraisal services: Import and Export Commodity Inspection Law Art. 37

[中文](../../../topics/economic/import-export-inspection-fee-collection.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-fee-collection.md)

Article 37 of the Law provides that inspection institutions and other inspection institutions conduct inspection and handle inspection/appraisal services under this Law and charge fees per relevant State regulations.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on inspection/appraisal services and fee regulations.

## Boundary checked by the model

- **Art. 37**: conduct inspection/appraisal per Law ∧ charge fees per State regulations.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Inspection/appraisal services"**: scope.
2. **"Charge fees per relevant State regulations"**: norms and standards.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 37 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
