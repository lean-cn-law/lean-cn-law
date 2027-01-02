## Import and Export Commodity Inspection Law Art. 7: Inspection Basis, Formulation of Mandatory Requirements and Reference to Foreign Standards

Article 7 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that listed commodities are inspected per mandatory national technical requirements; where not yet formulated, they shall be formulated timely according to law; before formulation, designated foreign standards may be referenced.

Module `CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7 first sentence (basis) | Listed commodities inspected per mandatory technical requirements → requirement holds. | `art7_inspection_basis_iff`, `art7_inspection_basis_negated_iff`, `art7_inspection_basis_edges` |
| Art. 7 second sentence (timely formulation) | Formulated ∨ formulated timely where not yet formulated → requirement holds. | `art7_timely_formulation_iff`, `art7_timely_formulation_negated_iff`, `art7_timely_formulation_edges` |
| Art. 7 third sentence (foreign standards) | Formulated ∨ before formulation may reference designated foreign standards → requirement holds. | `art7_foreign_standard_reference_iff`, `art7_foreign_standard_reference_negated_iff`, `art7_foreign_standard_reference_edges` |

**Not included.** Specific findings on listed commodities, mandatory requirements, timely formulation and foreign standard designation are left to external facts or authoritative interpretation; "may reference" is permissive.

**Usage note.** The sentences are modeled separately, sharing the complete Article 7 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.StandardsFormulationAndReference`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/StandardsFormulationAndReference.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-standards-formulation.json`](../../../../data/semantic_coverage/import-export-inspection-standards-formulation.json).
