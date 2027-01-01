# Pre-release quality supervision and inspection of listed export commodities: Import and Export Commodity Inspection Law Art. 20

[中文](../../../topics/economic/import-export-inspection-pre-release-quality.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-pre-release-quality.md)

Article 20 of the Law provides that inspection institutions may conduct pre-release quality supervision and inspection per State regulations as needed to facilitate foreign trade.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on listed export commodities, trade-facilitation need and inspection; "may" is permissive.

## Boundary checked by the model

- **Art. 20**: not listed export commodity ∨ institution may conduct pre-release quality supervision and inspection per State regulations.

## Examples and boundaries

- Holds where not listed or listed and may conduct; negated where listed and may not; undetermined where listing undetermined and may not.

## Questions for legal review

1. **"Pre-release quality supervision and inspection"**: scope and objects.
2. **"As needed to facilitate foreign trade"**: discretion test.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 20 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
