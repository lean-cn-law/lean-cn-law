# Internal supervision system and separation/restraint of main posts: Import and Export Commodity Inspection Law Art. 30

[中文](../../../topics/economic/import-export-inspection-internal-supervision.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-internal-supervision.md)

Article 30 of the Law requires internal supervision systems and clarified, separated and mutually restrained duties of main posts.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on internal supervision, enforcement supervision and post duties.

## Boundary checked by the model

- **Art. 30(1)**: establish internal supervision system ∧ supervise staff enforcement activities.
- **Art. 30(2)**: main post duties clear ∧ separated and mutually restrained.

## Examples and boundaries

- Each paragraph holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Duties of main posts"**: list and boundaries.
2. **"Mutually separated and restrained"**: separation standard.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
