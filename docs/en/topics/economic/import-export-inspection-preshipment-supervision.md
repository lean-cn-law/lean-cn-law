# Pre-shipment inspection, supervision of manufacture or loading for important imported commodities and large complete equipment: Import and Export Commodity Inspection Law Art. 14

[中文](../../../topics/economic/import-export-inspection-preshipment-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-preshipment-supervision.md)

Article 14 of the Law requires contractual pre-shipment inspection/supervision, departmental supervision and possible participation of inspection institutions.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on scope, contractual inspection/supervision, departmental supervision and personnel.

## Boundary checked by the model

- **Art. 14**: important commodities/equipment ∧ contractual pre-inspection/supervision ∧ departmental supervision ∧ inspection institution may send personnel as needed.

## Examples and boundaries

- Holds when all four hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Important imported commodities and large complete equipment"**: scope test.
2. **"Pre-shipment inspection, supervision of manufacture or loading"**: relation between contract and statutory requirements.
3. **"Competent department strengthens supervision"**: subject and methods.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 14 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
