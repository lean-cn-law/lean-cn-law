# Certification management by the certification and accreditation supervision department: Import and Export Commodity Inspection Law Art. 23

[中文](../../../topics/economic/import-export-inspection-certification-management.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-certification-management.md)

Article 23 of the Law provides that the State Council certification and accreditation supervision department implements certification management under the unified national certification system.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the supervision department, unified certification system and management.

## Boundary checked by the model

- **Art. 23**: State Council certification supervision department implements certification management under unified national system.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Unified national certification system"**: composition and scope.
2. **"Relevant import and export commodities"**: goods covered.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
