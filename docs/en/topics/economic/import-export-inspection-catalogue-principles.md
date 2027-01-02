# Inspection principles and catalogue of commodities subject to inspection: Import and Export Commodity Inspection Law Art. 4

[中文](../../../topics/economic/import-export-inspection-catalogue-principles.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-catalogue-principles.md)

Article 4 of the Law provides that inspection follows five principles, and the national inspection department formulates and adjusts the catalogue and publishes it for implementation.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the five principles and formulation/adjustment/publication of the catalogue.

## Boundary checked by the model

- **Art. 4**: five principles (human health/safety, animal/plant life/health, environment, fraud prevention, national security) ∧ national department formulates/adjusts/publishes catalogue.

## Examples and boundaries

- Holds when all six hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Preventing fraud"**: scope.
2. **"Catalogue subject to inspection"**: formulation/adjustment procedure and publication form.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 4 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
