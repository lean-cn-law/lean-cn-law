## Import and Export Commodity Inspection Law Art. 29: Lawful Performance, Team Building, Training/Assessment and Professional Ethics

Article 29 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) sets requirements for lawful performance, team building and staff qualities, regular training/assessment, and professional ethics.

Module `CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29(1) (lawful performance) | Comply with law ∧ safeguard national interest ∧ enforce per authority/procedure ∧ accept supervision → paragraph 1 holds. | `art29_lawful_performance_iff`, `art29_lawful_performance_negated_iff`, `art29_lawful_performance_edges` |
| Art. 29(2) first sentence (team building) | Strengthen team ∧ staff have good political/professional qualities → requirement holds. | `art29_team_building_iff`, `art29_team_building_negated_iff`, `art29_team_building_edges` |
| Art. 29(2) second sentence (training/assessment) | Regular training/assessment ∧ pass before post → requirement holds. | `art29_training_assessment_iff`, `art29_training_assessment_negated_iff`, `art29_training_assessment_edges` |
| Art. 29(3) (ethics) | Loyal to duty ∧ civil service ∧ observe ethics ∧ no abuse/private gain → paragraph 3 holds. | `art29_conduct_iff`, `art29_conduct_negated_iff`, `art29_conduct_edges` |

**Not included.** Specific findings on lawful performance, supervision, team building, training/assessment and ethics are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and sentences are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-duty-conduct-team.json`](../../../../data/semantic_coverage/import-export-inspection-duty-conduct-team.json).
