# Conformity assessment activities and procedures, and adoption of inspection results: Import and Export Commodity Inspection Law Art. 6

[中文](../../../topics/economic/import-export-inspection-conformity-assessment.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-conformity-assessment.md)

Article 6 of the Law defines mandatory inspection as conformity assessment, lists procedures, and provides for adoption of results and catalogue management of inspection institutions.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on listed commodities, technical requirements, procedures, adoption and catalogue management.

## Boundary checked by the model

- **Paragraph 1**: inspection is conformity assessment on listed commodities meeting mandatory national technical requirements.
- **Paragraph 2**: conformity assessment procedures include listed items and combinations.
- **Paragraph 3**: inspection institutions' results may be adopted; national department applies catalogue management to institutions.

## Examples and boundaries

- Each model has a single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Mandatory requirements of national technical specifications"**: scope and updates.
2. **"Adoption of inspection results"**: conditions and liability.
3. **"Catalogue management"**: entry and exit mechanism for institutions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean --check-downstream`: 8 candidates (8 valid, 0 invalid), 8/8 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
