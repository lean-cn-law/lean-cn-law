## Import and Export Commodity Inspection Law Art. 36: Administrative Sanction and Criminal Liability for Staff Misconduct

Article 36 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides for administrative sanctions for abuse of power/intentional obstruction, fraud/falsification of inspection results or dereliction/delay of certification, and criminal liability where a crime is constituted.

Module `CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 36 (three misconducts) | Any of abuse/obstruction, fraud/falsification, dereliction/delay → misconduct holds. | `art36_misconduct_iff`, `art36_misconduct_negated_iff`, `art36_misconduct_edges` |
| Art. 36 (administrative sanction) | No misconduct ∨ sanction given according to law → requirement holds. | `art36_administrative_sanction_iff`, `art36_administrative_sanction_negated_iff`, `art36_administrative_sanction_edges` |
| Art. 36 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → requirement holds. | `art36_criminal_liability_iff`, `art36_criminal_liability_negated_iff`, `art36_criminal_liability_edges` |

**Not included.** Specific findings on misconduct, administrative sanctions and crime elements are left to external facts or authoritative interpretation.

**Usage note.** Art. 36 is modeled by misconduct, administrative sanction and criminal liability. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.StaffMisconductAndLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StaffMisconductAndLiability.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第036条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-staff-misconduct-liability.json`](../../../../data/semantic_coverage/import-export-inspection-staff-misconduct-liability.json).
