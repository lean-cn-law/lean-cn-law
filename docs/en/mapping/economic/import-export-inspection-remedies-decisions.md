## Import and Export Commodity Inspection Law Art. 28: Remedies Against Re-inspection Conclusions or Penalty Decisions

Article 28 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that parties dissatisfied with a re-inspection conclusion or penalty decision may apply for administrative reconsideration or file an administrative lawsuit according to law.

Module `CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 (remedies) | Not dissatisfied ∨ may apply for reconsideration or lawsuit → Art. 28 holds. | `art28_remedies_against_decisions_iff`, `art28_remedies_against_decisions_negated_iff`, `art28_remedies_against_decisions_edges` |

**Not included.** Specific findings on dissatisfaction with conclusions/decisions and administrative reconsideration/litigation are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 28 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.RemediesAgainstDecisions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/RemediesAgainstDecisions.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-remedies-decisions.json`](../../../../data/semantic_coverage/import-export-inspection-remedies-decisions.json).
