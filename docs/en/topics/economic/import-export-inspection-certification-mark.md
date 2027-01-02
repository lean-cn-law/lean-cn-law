# Quality certification by agreement or foreign entrustment and quality certification marks: Import and Export Commodity Inspection Law Art. 24

[中文](../../../topics/economic/import-export-inspection-certification-mark.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-certification-mark.md)

Article 24 of the Law provides that certification bodies may conduct quality certification by agreement or foreign entrustment, and permit use of quality certification marks on certified commodities.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on agreements, entrustment, certification bodies and marks; "may" is permissive.

## Boundary checked by the model

- **Art. 24**: certification per agreement/entrustment ∧ permit use of quality certification marks on certified commodities.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"By agreement or entrusted by foreign bodies"**: relationship of the two modes.
2. **"Quality certification marks"**: management and use.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 24 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
