# Commencement: Import and Export Commodity Inspection Law Art. 39

[中文](../../../topics/economic/import-export-inspection-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/Commencement.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-commencement.md)

Article 39 of the Law provides that the Law takes effect on 1 August 1989.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29; consolidated text retains the original commencement provision).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on effective date and taking effect.

## Boundary checked by the model

- **Art. 39**: effective date is 1989-08-01 ∧ Law takes effect on 1989-08-01.

## Examples and boundaries

- Holds where date is 1989-08-01 and taking-effect fact holds; 1989-07-31, 1990-08-01, 2021-04-29 negated; invalid dates fail closed.

## Questions for legal review

1. **"Effective from 1 August 1989"**: whether the date is included.
2. Relation between consolidated metadata effective date (2021-04-29) and the original commencement provision.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 39 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.Commencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/Commencement.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
