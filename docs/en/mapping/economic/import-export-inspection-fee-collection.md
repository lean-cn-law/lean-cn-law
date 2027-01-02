## Import and Export Commodity Inspection Law Art. 37: Fees for Inspection and Inspection/Appraisal Services

Article 37 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that inspection institutions and other inspection institutions conduct inspection and handle inspection/appraisal services under this Law and charge fees per relevant State regulations.

Module `CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 37 (fee collection) | Conduct inspection/appraisal per Law ∧ charge fees per State regulations → Art. 37 holds. | `art37_fee_collection_iff`, `art37_fee_collection_negated_iff`, `art37_fee_collection_edges` |

**Not included.** Specific findings on inspection/appraisal services and fee regulations are left to external facts or authoritative interpretation.

**Usage note.** Art. 37 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.FeeCollection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/FeeCollection.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第037条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-fee-collection.json`](../../../../data/semantic_coverage/import-export-inspection-fee-collection.json).
