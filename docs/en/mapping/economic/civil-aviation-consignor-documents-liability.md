## Civil Aviation Law Art. 126: Consignor's Duty to Provide Materials and Documents and Liability

Article 126 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) provides the consignor's duty to provide necessary materials and documents, liability for loss caused by defective materials, and the exception that the carrier has no duty to inspect them.

Module `CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`, namespace `CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 126(1) first sentence (provision of materials) | Consignor provides necessary materials and documents so statutory formalities can be completed before delivery → first sentence holds. | `art126_provide_materials_iff`, `art126_provide_materials_negated_iff`, `art126_provide_materials_edges` |
| Art. 126(1) second sentence (consignor liability) | (Materials missing ∨ inadequate ∨ non-compliant) ∧ causes loss ∧ not caused by fault of the carrier or its servants or agents → consignor liable to carrier. | `art126_consignor_documents_liability_iff`, `art126_consignor_documents_liability_negated_iff`, `art126_consignor_documents_liability_edges` |
| Art. 126(2) (carrier has no inspection duty) | No other provision of law or administrative regulation ∧ carrier has no duty to inspect the materials or documents in the preceding paragraph → paragraph 2 holds. | `art126_carrier_inspection_duty_iff`, `art126_carrier_inspection_duty_negated_iff`, `art126_carrier_inspection_duty_edges` |

**Not included.** Determining the scope of necessary materials and documents, statutory formalities, loss, fault of the carrier or its servants or agents, and other provisions of law or administrative regulations is left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately; the two sentences of paragraph 1 share the complete quotation of paragraph 1. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect. Together with the PRs for Arts. 118, 119, 121, 122, 123 and 124, this covers the seven previously unregistered articles of the Civil Aviation Law, bringing coverage to 262/262.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第126条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-consignor-documents-liability.json`](../../../../data/semantic_coverage/civil-aviation-consignor-documents-liability.json).
