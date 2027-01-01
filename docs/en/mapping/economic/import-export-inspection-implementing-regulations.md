## Import and Export Commodity Inspection Law Art. 38: State Council Formulates Implementing Regulations

Article 38 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that the State Council formulates implementing regulations in accordance with this Law.

Module `CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 38 (implementing regulations) | State Council formulates implementing regulations per Law → Art. 38 holds. | `art38_implementing_regulations_iff`, `art38_implementing_regulations_negated_iff`, `art38_implementing_regulations_edges` |

**Not included.** Specific findings on the State Council's formulation are left to external facts or authoritative interpretation.

**Usage note.** Art. 38 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ImplementingRegulations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ImplementingRegulations.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第038条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-implementing-regulations.json`](../../../../data/semantic_coverage/import-export-inspection-implementing-regulations.json).
