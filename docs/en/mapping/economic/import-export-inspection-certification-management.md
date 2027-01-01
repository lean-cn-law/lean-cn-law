## Import and Export Commodity Inspection Law Art. 23: Certification Management by the Certification and Accreditation Supervision Department

Article 23 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that the State Council certification and accreditation supervision department implements certification management for relevant import and export commodities under the unified national certification system.

Module `CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 (certification management) | Department implements certification management under unified national system → Art. 23 holds. | `art23_certification_management_iff`, `art23_certification_management_negated_iff`, `art23_certification_management_edges` |

**Not included.** Specific findings on the supervision department, unified certification system and certification management are left to external facts or authoritative interpretation.

**Usage note.** Art. 23 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationManagement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationManagement.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-certification-management.json`](../../../../data/semantic_coverage/import-export-inspection-certification-management.json).
