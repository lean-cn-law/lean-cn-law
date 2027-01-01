# Remedies against re-inspection conclusions or penalty decisions: Import and Export Commodity Inspection Law Art. 28

[中文](../../../topics/economic/import-export-inspection-remedies-decisions.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-remedies-decisions.md)

Article 28 of the Law provides that parties dissatisfied with a re-inspection conclusion or penalty decision may apply for administrative reconsideration or file an administrative lawsuit according to law.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on re-inspection conclusions, penalty decisions, reconsideration or litigation; "may" is permissive.

## Boundary checked by the model

- **Art. 28**: not dissatisfied ∨ may apply for reconsideration or lawsuit according to law.

## Examples and boundaries

- Holds where dissatisfied with remedy available; negated where dissatisfied without remedy; undetermined where dissatisfaction undetermined without remedy.

## Questions for legal review

1. **"Re-inspection conclusion"**: procedure and effect.
2. **"May apply for reconsideration or file lawsuit"**: choice between remedies.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
