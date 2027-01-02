## Import and Export Commodity Inspection Law Art. 6: Conformity Assessment Activities and Procedures, and Adoption of Inspection Results

Article 6 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) defines mandatory inspection as conformity assessment on whether listed commodities meet mandatory national technical requirements, lists conformity assessment procedures, and provides that inspection institutions' results may be adopted and inspection institutions are subject to catalogue management.

Module `CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6(1) (definition) | Inspection is conformity assessment on listed commodities meeting mandatory technical requirements → paragraph 1 holds. | `art6_mandatory_inspection_definition_iff`, `art6_mandatory_inspection_definition_negated_iff`, `art6_mandatory_inspection_definition_edges` |
| Art. 6(2) (procedures) | Procedures include listed items and combinations → paragraph 2 holds. | `art6_procedures_iff`, `art6_procedures_negated_iff`, `art6_procedures_edges` |
| Art. 6(3) first sentence (adoption) | Inspection institution may adopt results → requirement holds. | `art6_results_adoption_iff`, `art6_results_adoption_negated_iff`, `art6_results_adoption_edges` |
| Art. 6(3) second sentence (catalogue management) | National department applies catalogue management to institutions → requirement holds. | `art6_institutions_catalogue_iff`, `art6_institutions_catalogue_negated_iff`, `art6_institutions_catalogue_edges` |

**Not included.** Specific findings on listed commodities, technical requirements, procedures and adoption/catalogue management are left to external facts or authoritative interpretation; "may adopt" is permissive.

**Usage note.** The paragraphs and sentences are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.ConformityAssessmentAndResults`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/ConformityAssessmentAndResults.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; 8/8 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-conformity-assessment.json`](../../../../data/semantic_coverage/import-export-inspection-conformity-assessment.json).
