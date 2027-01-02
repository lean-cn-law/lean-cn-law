## Import and Export Commodity Inspection Law Art. 9: Interface with Inspection by Other Inspection Institutions

Article 9 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that where laws or administrative regulations require other inspection institutions to inspect commodities or items, relevant laws and administrative regulations apply.

Module `CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 9 (other institutions) | Required by law/administrative regulation ∧ handled per relevant rules → Art. 9 holds. | `art9_other_institutions_iff`, `art9_other_institutions_negated_iff`, `art9_other_institutions_edges` |

**Not included.** Specific findings on legal basis, other institutions and handling are left to external facts or authoritative interpretation.

**Usage note.** Art. 9 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.OtherInstitutions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/OtherInstitutions.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第009条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-other-institutions.json`](../../../../data/semantic_coverage/import-export-inspection-other-institutions.json).
