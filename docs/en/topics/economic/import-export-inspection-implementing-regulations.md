# State Council formulates implementing regulations: Import and Export Commodity Inspection Law Art. 38

[中文](../../../topics/economic/import-export-inspection-implementing-regulations.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/ImplementingRegulations.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-implementing-regulations.md)

Article 38 of the Law provides that the State Council formulates implementing regulations in accordance with this Law.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the State Council's formulation.

## Boundary checked by the model

- **Art. 38**: State Council formulates implementing regulations per this Law.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Implementing regulations"**: procedure and effect.
2. Relationship with existing implementing regulations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 38 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ImplementingRegulations.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
