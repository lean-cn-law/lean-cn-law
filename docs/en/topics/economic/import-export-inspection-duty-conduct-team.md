# Lawful performance, team building, training/assessment and professional ethics: Import and Export Commodity Inspection Law Art. 29

[中文](../../../topics/economic/import-export-inspection-duty-conduct-team.md) · [Lean model](../../../../CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean) · [Mapping shard](../../mapping/economic/import-export-inspection-duty-conduct-team.md)

Article 29 of the Law sets requirements for lawful performance, team building, training/assessment and professional ethics.

## Source and scope

- PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29).
- Does not duplicate existing `ImportExportInspection` modules.
- Not included: specific findings on lawful performance, supervision, team building, training/assessment and ethics.

## Boundary checked by the model

- **Paragraph 1**: comply with law ∧ safeguard national interest ∧ enforce per authority/procedure ∧ accept supervision.
- **Paragraph 2 first sentence**: strengthen team ∧ staff good political/professional qualities.
- **Paragraph 2 second sentence**: regular training/assessment ∧ pass before post.
- **Paragraph 3**: loyal to duty ∧ civil service ∧ observe ethics ∧ no abuse/private gain.

## Examples and boundaries

- Each conjunctive model holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Strict enforcement per statutory authority and procedure"**: discretion benchmarks.
2. **"Pass assessment"**: standards and qualification.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication; it does not erase existing defect-ledger leads for this Law.
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
