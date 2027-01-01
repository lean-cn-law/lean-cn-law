# Inspection basis, formulation of mandatory requirements and reference to foreign standards: Import and Export Commodity Inspection Law Art. 7

[中文](../../../topics/economic/import-export-inspection-standards-formulation.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-standards-formulation.md)

Article 7 of the Law provides that listed commodities are inspected per mandatory national technical requirements; where not yet formulated, they shall be formulated timely according to law; before formulation, designated foreign standards may be referenced.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on listed commodities, technical requirements, formulation and foreign standards.

## Boundary checked by the model

- **First sentence**: listed commodities inspected per mandatory national technical requirements.
- **Second sentence**: where not yet formulated → formulate timely according to law (conditional).
- **Third sentence**: before formulation may reference designated foreign standards (conditional).

## Examples and boundaries

- Sentences 2 and 3 hold when condition negated or duty/permission holds; negated when condition holds without duty/permission; undetermined when condition undetermined without duty/permission.

## Questions for legal review

1. **"Mandatory requirements of national technical specifications"**: transitional arrangements.
- **"Designated foreign standards"**: scope and effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
