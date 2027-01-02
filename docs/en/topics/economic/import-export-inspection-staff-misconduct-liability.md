# Administrative sanction and criminal liability for staff misconduct: Import and Export Commodity Inspection Law Art. 36

[中文](../../../topics/economic/import-export-inspection-staff-misconduct-liability.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-staff-misconduct-liability.md)

Article 36 of the Law provides for administrative sanctions and criminal liability for three types of staff misconduct.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the three misconducts, administrative sanctions and crime elements.

## Boundary checked by the model

- **Three misconducts**: abuse of power/intentional obstruction, fraud/falsification, dereliction/delay — any one.
- **Administrative sanction**: no misconduct ∨ sanction given according to law.
- **Criminal liability**: no crime ∨ criminal liability pursued according to law.

## Examples and boundaries

- Holds if any misconduct holds; negated if all negated.
- Conditional administrative and criminal liability models follow three-valued semantics.

## Questions for legal review

1. **"Intentional obstruction" and "falsification of results"**: determination.
2. **"Criminal liability if a crime is constituted"**: interface with crimes.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 36 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
