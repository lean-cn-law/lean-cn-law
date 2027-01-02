## Import and Export Commodity Inspection Law Art. 14: Pre-shipment Inspection, Supervision of Manufacture or Loading for Important Imported Commodities and Large Complete Equipment

Article 14 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) requires consignees of important imported commodities and large complete equipment to conduct pre-shipment inspection, supervision of manufacture or loading in the exporting country per contract, competent departments to strengthen supervision, and inspection institutions may send inspectors to participate as needed.

Module `CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 14 (pre-shipment inspection/supervision) | Important commodities/equipment ∧ pre-inspection/supervision per contract ∧ departmental supervision ∧ inspection institution may send personnel → Art. 14 holds. | `art14_preshipment_inspection_supervision_iff`, `art14_preshipment_inspection_supervision_negated_iff`, `art14_preshipment_inspection_supervision_edges` |

**Not included.** Specific findings on scope of commodities/equipment, contractual pre-shipment inspection/supervision, departmental supervision and sending personnel are left to external facts or authoritative interpretation; "may send" is permissive.

**Usage note.** Art. 14 is a conjunction of four requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第014条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-preshipment-supervision.json`](../../../../data/semantic_coverage/import-export-inspection-preshipment-supervision.json).
