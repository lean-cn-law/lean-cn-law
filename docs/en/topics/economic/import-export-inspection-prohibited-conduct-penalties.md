# Prohibited conduct, administrative fine and criminal liability: Import and Export Commodity Inspection Law Art. 33

[中文](../../../topics/economic/import-export-inspection-prohibited-conduct-penalties.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-prohibited-conduct-penalties.md)

Article 33 of the Law provides administrative liability (stop order, confiscation, fine 50%–300% of goods value) and criminal liability for four prohibited conducts.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the four conducts, orders, confiscation, goods/fine amounts and crime elements.

## Boundary checked by the model

- **Four conducts**: any one triggers.
- **Administrative liability**: ordered to stop ∧ confiscation ∧ fine between 50% and 300% of goods value.
- **Criminal liability**: pursued when crime constituted.

## Examples and boundaries

- Goods value 100 fen: fine 50 holds, 49 negated, 300 holds, 301 negated; goods value 201 fen fine 100 negated (below 50%).
- Conditional: administrative model holds when no prohibited conduct; negated when crime constituted without pursuit; undetermined when partly undetermined.

## Questions for legal review

1. **"Adulteration, fake, inferior"**: boundaries of the four conducts.
2. **"Goods value"**: calculation basis.
3. **"Criminal liability if a crime is constituted"**: interface with crimes (e.g. production/sale of fake products).

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 33 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ProhibitedConductPenalties.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
