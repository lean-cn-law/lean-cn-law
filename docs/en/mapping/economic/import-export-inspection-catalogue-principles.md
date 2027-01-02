## Import and Export Commodity Inspection Law Art. 4: Inspection Principles and Catalogue of Commodities Subject to Inspection

Article 4 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that inspection follows five principles (protecting human health and safety; protecting animal or plant life and health; protecting the environment; preventing fraud; safeguarding national security), and that the national inspection department formulates and adjusts the catalogue of commodities subject to inspection and publishes it for implementation.

Module `CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 (principles and catalogue) | All five principles hold ∧ national department formulates/adjusts/publishes catalogue → Art. 4 holds. | `art4_catalogue_principles_iff`, `art4_catalogue_principles_negated_iff`, `art4_catalogue_principles_edges` |

**Not included.** Specific findings on the five principles and formulation, adjustment and publication of the catalogue are left to external facts or authoritative interpretation.

**Usage note.** Art. 4 is a conjunction of six requirements (five principles plus catalogue duty). The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.CataloguePrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/CataloguePrinciples.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-catalogue-principles.json`](../../../../data/semantic_coverage/import-export-inspection-catalogue-principles.json).
