## Import and Export Commodity Inspection Law Art. 1: Purpose

Article 1 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) states the purposes of strengthening inspection work, standardising inspection conduct, safeguarding public interests and lawful rights of interested parties, and promoting sound development of foreign economic and trade relations.

Module `CnLaw.Semantics.Economic.ImportExportInspection.Purpose`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.Purpose`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 1 (four purposes) | Strengthen work ∧ standardise conduct ∧ safeguard interests ∧ promote trade relations → Art. 1 holds. | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**Not included.** Specific findings on the four purposes are left to external facts or authoritative interpretation.

**Usage note.** Art. 1 is a conjunction of four purposes. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/Purpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; 13/13 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第001条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-purpose.json`](../../../../data/semantic_coverage/import-export-inspection-purpose.json).
