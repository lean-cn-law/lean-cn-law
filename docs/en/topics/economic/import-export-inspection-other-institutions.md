# Interface with inspection by other inspection institutions: Import and Export Commodity Inspection Law Art. 9

[中文](../../../topics/economic/import-export-inspection-other-institutions.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-other-institutions.md)

Article 9 of the Law provides that where laws or administrative regulations require other inspection institutions, relevant provisions apply.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on legal basis, other institutions and handling.

## Boundary checked by the model

- **Art. 9**: required by law/administrative regulation ∧ handled per relevant rules.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Other inspection institutions"**: scope and qualification.
2. **"Handled per relevant laws and administrative regulations"**: interface with special laws.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 9 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
