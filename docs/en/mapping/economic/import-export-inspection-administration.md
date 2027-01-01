## Import and Export Commodity Inspection Law Art. 2: National Inspection Department and Local Inspection Institutions

Article 2 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that the State Council establishes the national inspection department in charge of national work, and local inspection institutions established by it manage inspection work in their jurisdictions.

Module `CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 first sentence (national department) | State Council establishes department in charge of national work → first sentence holds. | `art2_national_department_iff`, `art2_national_department_negated_iff`, `art2_national_department_edges` |
| Art. 2 second sentence (local institutions) | Local institutions manage work in jurisdiction → second sentence holds. | `art2_local_institutions_iff`, `art2_local_institutions_negated_iff`, `art2_local_institutions_edges` |

**Not included.** Specific findings on establishment, scope of charge and management are left to external facts or authoritative interpretation.

**Usage note.** The sentences are modeled separately, sharing the complete Article 2 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.AdministrationAndInstitutions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/AdministrationAndInstitutions.lean --check-downstream` (4 candidates: 4 valid, 0 invalid; 4/4 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-administration.json`](../../../../data/semantic_coverage/import-export-inspection-administration.json).
