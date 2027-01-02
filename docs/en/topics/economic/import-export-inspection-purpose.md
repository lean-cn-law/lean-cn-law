# Purpose: Import and Export Commodity Inspection Law Art. 1

[中文](../../../topics/economic/import-export-inspection-purpose.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-purpose.md)

Article 1 of the Import and Export Commodity Inspection Law states the purposes of strengthening inspection work, standardising conduct, safeguarding public interests and lawful rights of interested parties, and promoting sound development of foreign economic and trade relations.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on the four purposes.

## Boundary checked by the model

- **Art. 1**: strengthen inspection work ∧ standardise conduct ∧ safeguard public interests and lawful rights ∧ promote foreign trade relations.

## Examples and boundaries

- Holds when all four hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Public interest"**: scope.
2. **"Lawful rights of interested parties"**: scope of parties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.Purpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean --check-downstream`: 13 candidates (13 valid, 0 invalid), 13/13 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
