# National inspection department and local inspection institutions: Import and Export Commodity Inspection Law Art. 2

[中文](../../../topics/economic/import-export-inspection-administration.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-administration.md)

Article 2 of the Law provides that the State Council establishes the national inspection department in charge of national work, and local inspection institutions manage work in their jurisdictions.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on establishment, scope of charge and management.

## Boundary checked by the model

- **First sentence**: State Council establishes national inspection department in charge of national work.
- **Second sentence**: local inspection institutions manage inspection work in their jurisdictions.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Local inspection institutions established by national department"**: hierarchy and affiliation.
2. **"Jurisdiction"**: delimitation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean --check-downstream`: 4 candidates (4 valid, 0 invalid), 4/4 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
