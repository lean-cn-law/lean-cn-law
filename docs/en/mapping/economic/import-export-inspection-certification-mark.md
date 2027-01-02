## Import and Export Commodity Inspection Law Art. 24: Quality Certification by Agreement or Foreign Entrustment and Quality Certification Marks

Article 24 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that certification bodies may conduct quality certification under agreements between the State Council certification supervision department and foreign bodies or entrusted by foreign bodies, and permit use of quality certification marks on certified commodities.

Module `CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 (certification and mark) | Certification per agreement/entrustment ∧ permit mark on certified commodities → Art. 24 holds. | `art24_certification_mark_and_agreements_iff`, `art24_certification_mark_and_agreements_negated_iff`, `art24_certification_mark_and_agreements_edges` |

**Not included.** Specific findings on agreements, foreign entrustment, certification bodies and marks are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 24 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CertificationMarkAndAgreements`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CertificationMarkAndAgreements.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-certification-mark.json`](../../../../data/semantic_coverage/import-export-inspection-certification-mark.json).
